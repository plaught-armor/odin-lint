/*
Strict mode: refuses every procedure it cannot show to be memory safe.

The rules in rules.odin look for known bugs and stay silent about what they do not follow. This does the reverse:
an expression, type or call it does not know is reported. What passes has no use after free, double free, free of
memory it does not own, dangling pointer or slice, or pointer into a container that has since grown.

Every place that can hold memory has one owner: a local variable, a struct field, an element. Reading a pointer or
slice out of it gives a borrow, which dies when the owner is freed, moved, reassigned or grown. What a procedure does
to the memory of its parameters is worked out from its body, so callers are checked against it without annotations.

	// static            on a struct field: it holds only literals
	// unsafe: reason    on a line, or the one above: the programmer vouches for it
	// trusted: reason   on an import: its procedures only borrow what they are given

Not covered: leaks, races, integer overflow (see checked.odin), stopping on nil or a bad index, and freeing with
another allocator than the one that allocated.
*/
package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:path/filepath"
import "core:strings"
import tf "core:odin/tool-format"

// Memory, named by the variable it is reached from and the way there. Tokens of the path:
// `.f` field, `^` through a pointer or into a container, `#` element, `#~N` the current element of loop N,
// `#-N` the ones that loop had before, `!` variant of a union, `*` anything below.
Spot :: struct {
	var:  i32,
	path: string,
}

TEMP :: Spot{-2, "^"} // what the temporary allocator gave out
GLOBAL :: i32(-3)
STACK :: i32(-1000) // and below: the unnamed variables that hold literals and call results
BINDING :: i32(-1_000_000_000) // minus the offset of a clause: what a type switch names there
LOOP :: i32(-1_500_000_000) // minus the offset of a loop: its borrow of what it goes over
MAX_TOKENS :: 8
MAX_ROUNDS :: 64

// What is known about the value of an expression. All empty for a plain one.
Value :: struct {
	type:   string,
	fresh:  bool, // owned by nobody yet
	static: bool, // a literal
	empty:  bool, // nil or {}
	src:    []Spot, // where it was read, if the place owns it
	roots:  []Spot, // what it points into
	parts:  []Value, // of a compound literal
	at:     int, // len(events) when it was made
}

Var :: struct {
	owned:  bool, // it owns what it holds. Else it is a borrow of roots
	by_ref: bool, // a loop or switch binding: another name for the place roots
	roots:  map[Spot]bool,
	killed: string, // why what it points at is gone
}

Strict_State :: struct {
	reachable: bool,
	vars:      map[i32]Var,
	dead:      map[Spot]string, // freed or moved out, and how
}

// What a procedure does to its parameters. A place's var is the index of the parameter.
Summary :: struct {
	events:  map[Spot]bool, // storage that changes: what points into it is lost
	dead:    map[Spot]bool, // freed or moved out when it returns
	results: []Result,
}

Result :: struct {
	owned, borrowed, static: bool,
	roots:                   map[Spot]bool,
}

Strict_Proc :: struct {
	c:       ^Check,
	name:    string,
	lit:     ^ast.Proc_Lit,
	params:  []Param,
	results: []Param,
	summary: Summary,
}

Param :: struct {
	name:     string,
	entity:   i32, // -1 for a result without a name
	type:     string,
	variadic: bool,
	unused:   bool, // a named result that the body never mentions: it stays empty
}

// Where something is declared. All instances of a generic procedure share it.
Decl_At :: struct {
	file, offset: int,
}

Node_Var :: struct {
	node:       ^ast.Node,
	is_literal: bool,
}

Strict :: struct {
	types:   Strict_Types,
	checks:  []Check,
	procs:   map[Decl_At]^Strict_Proc,
	lits:    map[^ast.Proc_Lit]^Strict_Proc,
	order:   [dynamic]^Strict_Proc,
	trusted: map[string]bool, // package names
	node_vars: map[Node_Var]i32,
	changed: bool,
	quiet:   bool,
}

// The walk over one procedure.
Walker :: struct {
	using strict: ^Strict,
	c:            ^Check,
	p:            ^Strict_Proc,
	s:            Strict_State,
	events:       [dynamic]Change,
	defers:       [dynamic]^ast.Stmt,
	targets:      [dynamic]Target,
	scope:        [dynamic]i32, // variables declared, innermost block last
	bound:        map[string]Bound, // what type switches name here
	names:        map[i32]string, // of variables that are not entities
}

Bound :: struct {
	var:  i32,
	type: string,
}

Change :: struct {
	place: Spot,
	why:   string,
}

// Whether the way there passes a union before any pointer: a new value may be of another type.
in_union :: proc(path: string) -> bool {
	until := strings.index_byte(path, '^')
	return strings.contains(path[:until] if until >= 0 else path, "!")
}

// Where break and continue go.
Target_Kind :: enum {
	Label, // left only by its name
	Switch,
	Loop,
}

Target :: struct {
	label:     string,
	kind:      Target_Kind,
	defers:    int, // how many there were outside
	scope:     int,
	breaks:    [dynamic]Strict_State,
	continues: [dynamic]Strict_State,
}

STRICT :: "strict"

run_strict :: proc(sem: ^tf.Semantics) -> []Finding {
	s := new(Strict)
	checks: [dynamic]Check
	for &exported in sem.exported {
		if strings.has_suffix(sem.files[exported.file], "_test.odin") {
			continue
		}
		c, ok := load_file(sem, &exported)
		if !ok {
			fail("cannot parse", sem.files[exported.file])
		}
		c.rule = STRICT
		append(&checks, c)
	}
	s.checks = checks[:]
	for e in sem.entities {
		if e.kind == .Type && e.type >= 0 && sem.types[e.type] != e.name {
			if e.name not_in s.types.texts {
				s.types.texts[e.name] = {}
			}
			append(&s.types.texts[e.name], sem.types[e.type])
		}
	}
	// From core:strings: the only type of another package that owns something.
	s.types.structs["Builder"] = {}
	append(&s.types.structs["Builder"], []Strict_Field{{name = "buf", type = "[dynamic]u8", entity = -1}})
	for &c in s.checks {
		collect_structs(&s.types, &c)
	}
	for &c in s.checks {
		check_declarations(s, &c)
		collect_strict_procs(s, &c)
	}
	s.quiet = true
	for round := 0; ; round += 1 {
		s.changed = false
		for p in s.order {
			walk_proc(s, p)
		}
		if !s.changed {
			break
		}
		if round == MAX_ROUNDS {
			fail("strict: the effects of the procedures do not settle")
		}
	}
	s.quiet = false
	for p in s.order {
		walk_proc(s, p)
	}
	findings: [dynamic]Finding
	for c in s.checks {
		append(&findings, ..c.findings[:])
	}
	return findings[:]
}

// A comment `// NAME` or `// NAME: reason` on `line`.
has_mark :: proc(c: ^Check, line: int, name: string) -> bool {
	for group in c.file.comments {
		for token in group.list {
			if token.pos.line != line {
				continue
			}
			text := strings.trim_space(strings.trim_prefix(token.text, "//"))
			if text == name || strings.has_prefix(text, name) && strings.has_prefix(text[len(name):], ": ") {
				return true
			}
		}
	}
	return false
}

refuse :: proc(s: ^Strict, c: ^Check, pos: tokenizer.Pos, format: string, args: ..any) {
	if s.quiet || has_mark(c, pos.line, "unsafe") || has_mark(c, pos.line - 1, "unsafe") {
		return
	}
	report(c, pos, format, ..args)
}

no :: proc(w: ^Walker, node: ^ast.Node, format: string, args: ..any) {
	refuse(w.strict, w.c, node.pos, format, ..args)
}

kind :: proc(w: ^Walker, type: string) -> Kind {
	return kind_of(&w.types, type)
}

// Core packages that need no mark. Those that start threads, reinterpret memory or talk to the system are left out.
@(rodata)
TRUSTED_CORE := []string {
	"core:math", "core:strings", "core:slice", "core:strconv", "core:fmt", "core:unicode", "core:hash", "core:log",
	"core:time", "core:mem", "base:intrinsics", "base:builtin", "core:bits", "core:testing",
}

// Whether the package at `path`, relative to the file of `c`, is one of those checked in this run.
@(private = "file")
is_checked_folder :: proc(s: ^Strict, c: ^Check, path: string) -> bool {
	folder, err := filepath.join({filepath.dir(c.sem.files[c.exported.file]), path}, context.allocator)
	if err != nil {
		return false
	}
	for other in s.checks {
		if filepath.dir(other.sem.files[other.exported.file]) == folder {
			return true
		}
	}
	return false
}

@(private = "file")
check_declarations :: proc(s: ^Strict, c: ^Check) {
	for import_decl in c.file.imports {
		path := strings.trim(import_decl.fullpath, "\"")
		known := has_mark(c, import_decl.pos.line, "trusted")
		if known {
			s.trusted[last_part(path)] = true
		}
		for name in TRUSTED_CORE {
			known ||= path == name || strings.has_prefix(path, name) && path[len(name)] == '/' && name != "core:mem"
		}
		known ||= !strings.contains(path, ":") && is_checked_folder(s, c, path)
		if !known {
			refuse(s, c, import_decl.pos, "%s is not checked: mark the import `// trusted: reason` if it only borrows what it is given", path)
		}
	}
	Visit :: struct {
		s: ^Strict,
		c: ^Check,
	}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil || is_inactive((^Visit)(v.data).c, node) {
			return nil
		}
		s, c := (^Visit)(v.data).s, (^Visit)(v.data).c
		#partial switch n in node.derived {
		case ^ast.Struct_Type:
			for field in n.fields.list {
				for name in field.names {
					type := entity_type(c, entity_at(c, name.pos.offset))
					k := kind_of(&s.types, type)
					switch {
					case k == .Raw || k == .Unknown:
						refuse(s, c, name.pos, "field %s: strict mode cannot follow a %s", text_of(c, name), type == "" ? "type it does not know" : type)
					case k != .Plain && n.is_raw_union:
						refuse(s, c, name.pos, "field %s: a #raw_union with references in it can be read as anything", text_of(c, name))
					case k != .Plain && .Using in field.flags:
						refuse(s, c, name.pos, "field %s: `using` gives what is in it two names", text_of(c, name))
					}
				}
			}
		case ^ast.Foreign_Block_Decl, ^ast.Foreign_Import_Decl:
			refuse(s, c, node.pos, "foreign code is not checked")
		}
		return v
	}
	k := Visit{s, c}
	v := ast.Visitor{visit, &k}
	for decl in c.file.decls {
		ast.walk(&v, decl)
		global, is_value := decl.derived.(^ast.Value_Decl)
		if !is_value || !global.is_mutable || is_inactive(c, decl) {
			continue
		}
		for name in global.names {
			e := entity(c, entity_at(c, name.pos.offset)) or_else nil
			if e == nil || kind_of(&s.types, entity_type(c, entity_at(c, name.pos.offset))) == .Plain || is_read_only(e) {
				continue
			}
			refuse(s, c, name.pos, "%s: a global that holds references can be changed from anywhere", e.name)
		}
	}
}

is_read_only :: proc(e: ^tf.Entity) -> bool {
	for a in e.attributes {
		if a.name == "rodata" {
			return true
		}
	}
	return false
}

last_part :: proc(path: string) -> string {
	return path[max(strings.last_index_byte(path, '/'), strings.last_index_byte(path, ':')) + 1:]
}

@(private = "file")
collect_strict_procs :: proc(s: ^Strict, c: ^Check) {
	add :: proc(s: ^Strict, c: ^Check, lit: ^ast.Proc_Lit, index: i32, name: string) {
		if lit in s.lits {
			if e := entity(c, index) or_else nil; e != nil {
				s.procs[{e.file, e.offset}] = s.lits[lit]
				s.lits[lit].name = name
			}
			return
		}
		p := new(Strict_Proc)
		p^ = {c = c, name = name, lit = lit}
		p.params = params_of(c, lit.type.params)
		p.results = params_of(c, lit.type.results)
		for &result in p.results {
			result.unused = result.entity >= 0 && !mentions(c, lit.body, result.entity)
		}
		p.summary.results = make([]Result, len(p.results))
		s.lits[lit] = p
		if e := entity(c, index) or_else nil; e != nil {
			s.procs[{e.file, e.offset}] = p
		}
		append(&s.order, p)
	}
	for found in c.procs {
		if !is_inactive(c, found.lit) {
			add(s, c, found.lit, -1, "a procedure")
		}
	}
	Visit :: struct {
		s:   ^Strict,
		c:   ^Check,
		add: proc(s: ^Strict, c: ^Check, lit: ^ast.Proc_Lit, index: i32, name: string),
	}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		k := (^Visit)(v.data)
		if decl, is_decl := node.derived.(^ast.Value_Decl); is_decl && !decl.is_mutable && !is_inactive(k.c, node) {
			for value, i in decl.values {
				if lit, is_lit := value.derived.(^ast.Proc_Lit); is_lit && lit.body != nil && i < len(decl.names) {
					k.add(k.s, k.c, lit, entity_at(k.c, decl.names[i].pos.offset), text_of(k.c, decl.names[i]))
				}
			}
		}
		return v
	}
	k := Visit{s, c, add}
	v := ast.Visitor{visit, &k}
	for decl in c.file.decls {
		ast.walk(&v, decl)
	}
}

@(private = "file")
params_of :: proc(c: ^Check, list: ^ast.Field_List) -> []Param {
	params: [dynamic]Param
	if list == nil {
		return nil
	}
	for field in list.list {
		if len(field.names) == 0 {
			append(&params, Param{type = written_type(c, field.type), entity = -1})
		}
		for name in field.names {
			at := name
			if poly, is_poly := name.derived.(^ast.Poly_Type); is_poly {
				at = poly.type
			}
			index := entity_at(c, at.pos.offset)
			type := entity_type(c, index)
			variadic: bool
			if field.type != nil {
				_, variadic = field.type.derived.(^ast.Ellipsis)
			}
			if type == "" {
				type = written_type(c, field.type)
			}
			if variadic && !strings.has_prefix(type, "[]") {
				type = fmt.aprintf("[]%s", strings.trim_prefix(type, ".."))
			}
			append(&params, Param{name = text_of(c, at), entity = text_of(c, at) == "_" ? -1 : index, type = type, variadic = variadic})
		}
	}
	return params[:]
}

// ---- Paths ----

// Takes the first token off a path.
next_token :: proc(path: string) -> (token, rest: string) {
	if path == "" {
		return
	}
	i := 1
	if path[0] == '.' || path[0] == '#' {
		for i < len(path) && !strings.contains_rune(".^#!*", rune(path[i])) {
			i += 1
		}
	}
	return path[:i], path[i:]
}

same_token :: proc(a, b: string) -> bool {
	if a[0] != '#' || b[0] != '#' {
		return a == b
	}
	// The current element of a loop is not one of those before it. Any other two may be the same.
	return len(a) == 1 || len(b) == 1 || a == b || a[2:] != b[2:]
}

Relation :: enum {
	Apart,
	Same,
	Holds, // a holds b
	Within, // a is within b
}

// How two places may overlap. `rest` is the way from the outer to the inner one.
relate :: proc(a, b: Spot) -> (r: Relation, rest: string) {
	if a.var != b.var {
		return .Apart, ""
	}
	x, y := a.path, b.path
	for x != "" && y != "" {
		tx, rx := next_token(x)
		ty, ry := next_token(y)
		if tx == "*" || ty == "*" {
			return (.Within if tx == "*" && ty != "*" else .Holds), "*"
		}
		if !same_token(tx, ty) {
			return .Apart, ""
		}
		x, y = rx, ry
	}
	switch {
	case x == "" && y == "":
		return .Same, ""
	case x == "":
		return .Holds, y
	}
	return .Within, x
}

// Whether something that points into `root` is lost when the storage `e` changes.
kills :: proc(e, root: Spot) -> bool {
	r, rest := relate(e, root)
	switch r {
	case .Holds:
		return strings.contains_any(rest, "^!*")
	case .Within:
		return rest == "*" || strings.has_suffix(root.path, "*")
	case .Same:
		return strings.has_suffix(root.path, "*")
	case .Apart:
	}
	return false
}

at_path :: proc(p: Spot, rest: string) -> Spot {
	path := p.path
	left := rest
	for left != "" && !strings.has_suffix(path, "*") {
		token, more := next_token(left)
		if count_tokens(path) >= MAX_TOKENS {
			token = "*"
		}
		path = strings.concatenate({path, token})
		left = more
	}
	return {p.var, path}
}

count_tokens :: proc(path: string) -> (n: int) {
	for rest := path; rest != ""; n += 1 {
		_, rest = next_token(rest)
	}
	return
}

at_paths :: proc(places: []Spot, rest: string) -> []Spot {
	out := make([]Spot, len(places))
	for p, i in places {
		out[i] = at_path(p, rest)
	}
	return out
}

union_places :: proc(a, b: []Spot) -> []Spot {
	out: [dynamic]Spot
	for list in ([2][]Spot{a, b}) {
		for p in list {
			known: bool
			for q in out {
				known ||= p == q
			}
			if !known {
				append(&out, p)
			}
		}
	}
	return out[:]
}

keys_of :: proc(m: map[Spot]$V) -> []Spot {
	out := make([dynamic]Spot, 0, len(m))
	for p in m {
		append(&out, p)
	}
	return out[:]
}

// Takes loop numbers out of a path: "#~3" and "#-3" become "#".
without_loops :: proc(p: Spot) -> Spot {
	out := Spot{p.var, ""}
	for rest := p.path; rest != ""; {
		token: string
		token, rest = next_token(rest)
		out.path = strings.concatenate({out.path, "#" if token[0] == '#' else token})
	}
	return out
}

// A place in words: the parameter `it` and "^.items^#" give "it.items[]".
name_of :: proc(w: ^Walker, p: Spot) -> string {
	switch {
	case p.var == TEMP.var:
		return "temporary memory"
	case p.var == GLOBAL:
		return "a global"
	}
	name, is_bound := w.names[p.var]
	if p.var <= STACK && !is_bound {
		return "a value without a name"
	}
	b := strings.builder_make()
	strings.write_string(&b, name if is_bound else w.c.sem.entities[p.var].name)
	for rest := p.path; rest != ""; {
		token: string
		token, rest = next_token(rest)
		switch token[0] {
		case '.':
			strings.write_string(&b, token)
		case '#':
			strings.write_string(&b, "[]")
		}
	}
	return strings.to_string(b)
}

names_of :: proc(w: ^Walker, places: []Spot) -> string {
	names: [dynamic]string
	for p in places {
		append(&names, name_of(w, p))
	}
	return strings.join(names[:], " or ")
}

// ---- Strict_State ----

copy_state :: proc(s: Strict_State) -> Strict_State {
	out := Strict_State {
		reachable = s.reachable,
		vars      = make(map[i32]Var, len(s.vars)),
		dead      = make(map[Spot]string, len(s.dead)),
	}
	for id, v in s.vars {
		fresh := v
		fresh.roots = make(map[Spot]bool, len(v.roots))
		for r in v.roots {
			fresh.roots[r] = true
		}
		out.vars[id] = fresh
	}
	for p, why in s.dead {
		out.dead[p] = why
	}
	return out
}

// What holds when either state may have been the one before.
join_state :: proc(w: ^Walker, a, b: Strict_State) -> Strict_State {
	if !a.reachable {
		return copy_state(b)
	}
	out := copy_state(a)
	if !b.reachable {
		return out
	}
	for id, theirs in b.vars {
		if id not_in out.vars {
			out.vars[id] = theirs
			continue
		}
		ours := &out.vars[id]
		if ours.owned != theirs.owned {
			ours.owned = false
			ours.roots[Spot{id, "*"}] = true // what it owned on the other way here
		}
		for r in theirs.roots {
			ours.roots[r] = true
		}
		if ours.killed == "" {
			ours.killed = theirs.killed
		}
	}
	for p, why in b.dead {
		if p not_in out.dead {
			out.dead[p] = why
		}
	}
	return out
}

same_state :: proc(a, b: Strict_State) -> bool {
	if a.reachable != b.reachable || len(a.vars) != len(b.vars) || len(a.dead) != len(b.dead) {
		return false
	}
	for id, x in a.vars {
		y, found := b.vars[id]
		if !found || x.owned != y.owned || len(x.roots) != len(y.roots) || (x.killed == "") != (y.killed == "") {
			return false
		}
		for r in x.roots {
			if r not_in y.roots {
				return false
			}
		}
	}
	for p in a.dead {
		if p not_in b.dead {
			return false
		}
	}
	return true
}

param_index :: proc(w: ^Walker, var: i32) -> int {
	for p, i in w.p.params {
		if p.entity == var && var >= 0 {
			return i
		}
	}
	return -1
}

// The place as callers know it. False for a place that only this procedure has.
seen_outside :: proc(w: ^Walker, p: Spot) -> (Spot, bool) {
	if p.var == TEMP.var {
		return p, true
	}
	i := param_index(w, p.var)
	out := without_loops(p)
	out.var = i32(i)
	return out, i >= 0
}

// The storage `p` changes: what points through it is lost.
event :: proc(w: ^Walker, p: Spot, node: ^ast.Node, what: string) {
	why := fmt.aprintf("%s on line %d", what, node.pos.line)
	append(&w.events, Change{p, why})
	for _, &v in w.s.vars {
		for r in v.roots {
			if v.killed == "" && kills(p, r) {
				v.killed = why
			}
		}
	}
	if outside, ok := seen_outside(w, p); ok {
		add_effect(w, &w.p.summary.events, outside)
	}
}

// Adds a place unless one that holds it is there. That also keeps recursive procedures from adding forever.
add_effect :: proc(w: ^Walker, places: ^map[Spot]bool, p: Spot) {
	for q in keys_of(places^) {
		if r, _ := relate(q, p); r == .Same || r == .Holds {
			return
		}
	}
	for q in keys_of(places^) {
		if r, _ := relate(p, q); r == .Holds {
			delete_key(places, q)
		}
	}
	places[p] = true
	w.changed = true
}

mark_dead :: proc(w: ^Walker, p: Spot, why: string) {
	for d in keys_of(w.s.dead) {
		if r, _ := relate(p, d); r == .Holds {
			delete_key(&w.s.dead, d)
		}
	}
	w.s.dead[p] = why
}

// Changes what a place holds: grows, frees or replaces it. Only through its owner.
change :: proc(w: ^Walker, p: Spot, node: ^ast.Node, why: string) -> bool {
	if p.var == GLOBAL {
		no(w, node, "a literal cannot be %s", why)
		return false
	}
	if p.var != TEMP.var && is_view(w, p) {
		no(w, node, "%s only borrows, so it cannot be %s", name_of(w, {p.var, ""}), why)
		return false
	}
	event(w, p, node, why)
	return true
}

// Whether anything the value points into changed after it was made.
still_good :: proc(w: ^Walker, v: Value, node: ^ast.Node) -> bool {
	for e in w.events[min(v.at, len(w.events)):] {
		for r in v.roots {
			if kills(e.place, r) {
				no(w, node, "this points into %s, which was %s", name_of(w, r), e.why)
				return false
			}
		}
	}
	return true
}

// Refuses the use of a place that was freed or moved out. `deep`: what it holds is used too.
check_alive :: proc(w: ^Walker, p: Spot, node: ^ast.Node, deep: bool) -> bool {
	for d, why in w.s.dead {
		r, _ := relate(d, p)
		if r == .Same || r == .Holds || deep && r == .Within {
			no(w, node, "%s was %s", name_of(w, d), why)
			return false
		}
	}
	return true
}

is_view :: proc(w: ^Walker, p: Spot) -> bool {
	v, known := w.s.vars[p.var]
	return !known || !v.owned
}

local_storage :: proc(w: ^Walker, p: Spot) -> bool {
	return (p.var >= 0 || p.var <= STACK) && param_index(w, p.var) < 0 && !strings.contains_any(p.path, "^*")
}

// What reading a place gives.
read_spots :: proc(w: ^Walker, places: []Spot, type: string, node: ^ast.Node, deep := true) -> Value {
	out := Value {
		type = type,
		at   = len(w.events),
	}
	k := kind(w, type)
	for p in places {
		if !check_alive(w, p, node, deep && k != .Plain) {
			return out
		}
	}
	if k == .Plain {
		return out
	}
	if k == .Unknown || k == .Raw {
		no(w, node, "strict mode cannot follow a %s", type == "" ? "value of a type it does not know" : type)
		return out
	}
	below := "^" if k == .Ref || strings.has_prefix(type, "[dynamic]") || strings.has_prefix(type, "map[") else "*"
	src: [dynamic]Spot
	views: bool
	for p in places {
		if p.var == GLOBAL {
			out.static = true
			continue
		}
		if v, known := w.s.vars[p.var]; known && !v.owned && !v.by_ref {
			if v.killed != "" {
				no(w, node, "%s points into %s, which was %s", name_of(w, {p.var, ""}), names_of(w, keys_of(v.roots)), v.killed)
			}
			out.roots = union_places(out.roots, keys_of(v.roots))
			out.static ||= len(v.roots) == 0
			views = true
			continue
		}
		append(&src, p)
		out.roots = union_places(out.roots, {at_path(p, below)})
	}
	if !views && !out.static {
		out.src = src[:]
	}
	return out
}

// Takes the value away from what owned it, to free it or to store it. `why` says which, as in "freed".
take :: proc(w: ^Walker, v: Value, node: ^ast.Node, why: string) -> bool {
	if kind(w, v.type) == .Plain || v.fresh || v.empty {
		return true
	}
	if len(v.parts) > 0 {
		ok := true
		for part in v.parts {
			ok = take(w, part, node, why) && ok
		}
		return ok
	}
	if v.static {
		no(w, node, "a literal cannot be %s: nobody owns it", why)
		return false
	}
	if len(v.src) == 0 {
		no(w, node, "this only borrows %s, so it cannot be %s", len(v.roots) == 0 ? "its memory" : names_of(w, v.roots), why)
		return false
	}
	said := fmt.aprintf("%s on line %d", why, node.pos.line)
	for p in v.src {
		if strings.has_suffix(p.path, "*") {
			no(w, node, "strict mode cannot tell which part of %s is %s", name_of(w, p), why)
			return false
		}
		event(w, p, node, why)
		mark_dead(w, p, said)
	}
	return true
}

// Stores a value in a place.
store :: proc(w: ^Walker, places: []Spot, type: string, v: Value, node: ^ast.Node, static := false) {
	k := kind(w, type)
	one := len(places) == 1
	for p in places {
		for d, why in w.s.dead {
			if r, _ := relate(d, p); r == .Holds {
				no(w, node, "%s was %s", name_of(w, d), why)
			}
		}
	}
	if k == .Plain {
		return
	}
	if k == .Unknown || k == .Raw {
		no(w, node, "strict mode cannot follow a %s", type == "" ? "value of a type it does not know" : type)
		return
	}
	still_good(w, v, node)
	taken: bool
	for p in places {
		if p.var == GLOBAL {
			no(w, node, "a global that holds references can be changed from anywhere")
			continue
		}
		if local_storage(w, p) {
			store_local(w, p, v, node, one)
			continue
		}
		if static {
			if !v.static && !v.empty {
				no(w, node, "%s is marked `// static`, and this is not a literal", name_of(w, p))
			}
			continue
		}
		if is_view(w, p) {
			no(w, node, "%s is a borrowed copy, so nothing can be stored through it", name_of(w, {p.var, ""}))
			continue
		}
		if !taken {
			take(w, v, node, "stored elsewhere")
			taken = true
		} else if !v.empty {
			no(w, node, "strict mode cannot tell where this is stored: %s", names_of(w, places))
		}
		event(w, p, node, "reassigned")
		if one {
			revive(w, p)
		}
	}
}

is_owner :: proc(w: ^Walker, v: Value) -> bool {
	if v.fresh || v.empty {
		return true
	}
	for part in v.parts {
		if kind(w, part.type) != .Plain && !is_owner(w, part) {
			return false
		}
	}
	return len(v.parts) > 0
}

@(private = "file")
store_local :: proc(w: ^Walker, p: Spot, v: Value, node: ^ast.Node, one: bool) {
	if p.var not_in w.s.vars {
		w.s.vars[p.var] = {owned = true}
	}
	var := &w.s.vars[p.var]
	owner := is_owner(w, v)
	if owner && (p.path == "" && one || var.owned) {
		// The names below this place now mean the new memory, so nothing may still use them for the old.
		event(w, p, node, "reassigned")
		if p.path == "" && one {
			var^ = {owned = true}
		}
		if one {
			revive(w, p)
		}
		return
	}
	// Nobody owns the old memory any more, so it is never freed and what points there stays good. A variant of a union
	// is in the variable itself.
	why := fmt.aprintf("reassigned on line %d", node.pos.line)
	for _, &other in w.s.vars {
		for r in other.roots {
			relation, rest := relate(p, r)
			if other.killed == "" && relation == .Holds && in_union(rest) {
				other.killed = why
			}
		}
	}
	if one {
		for d in keys_of(w.s.dead) {
			relation, rest := relate(p, d)
			if (relation == .Same || relation == .Holds) && !strings.contains_any(rest, "^#*") {
				delete_key(&w.s.dead, d)
			}
		}
	}
	var = &w.s.vars[p.var]
	if p.path == "" && one {
		var^ = {}
	} else if var.owned {
		var.owned = false
		var.roots[Spot{p.var, "*"}] = true
	}
	for r in v.roots {
		var.roots[r] = true
	}
}

// A new value was put in the place, so what was freed there no longer matters.
revive :: proc(w: ^Walker, p: Spot) {
	for rest := p.path; rest != ""; {
		token: string
		token, rest = next_token(rest)
		if token == "#" || token == "*" || strings.has_prefix(token, "#-") {
			return // some element, not known which
		}
	}
	for d in keys_of(w.s.dead) {
		if r, _ := relate(p, d); r == .Same || r == .Holds {
			delete_key(&w.s.dead, d)
		}
	}
}

// ---- Procedures ----

walk_proc :: proc(s: ^Strict, p: ^Strict_Proc) {
	w := Walker {
		strict = s,
		c      = p.c,
		p      = p,
	}
	w.s.reachable = true
	for param, i in p.params {
		k := kind(&w, param.type)
		if k == .Unknown || k == .Raw {
			refuse(s, p.c, p.lit.pos, "parameter %d, %s: strict mode cannot follow a %s", i + 1, param.name, param.type == "" ? "type it does not know" : param.type)
		}
		if param.entity >= 0 {
			w.s.vars[param.entity] = {owned = true}
		}
	}
	for result in p.results {
		k := kind(&w, result.type)
		if k == .Unknown || k == .Raw {
			refuse(s, p.c, p.lit.pos, "strict mode cannot follow a result of type %s", result.type)
		}
		if result.entity >= 0 {
			w.s.vars[result.entity] = {owned = true}
		}
	}
	if .No_Bounds_Check in p.lit.tags {
		refuse(s, p.c, p.lit.pos, "#no_bounds_check: an index out of range is not caught")
	}
	if p.lit.type.calling_convention != nil {
		if name, is_name := p.lit.type.calling_convention.(string); is_name && name != "\"contextless\"" && name != "\"odin\"" {
			refuse(s, p.c, p.lit.pos, "foreign code calls this: what it passes is not checked")
		}
	}
	walk_stmt(&w, p.lit.body)
	if w.s.reachable {
		leave_proc(&w, nil, p.lit.body)
	}
}

// What a named result holds.
named_result :: proc(w: ^Walker, r: Param, node: ^ast.Node) -> Value {
	if r.unused {
		return {type = r.type, empty = true, at = len(w.events)}
	}
	return read_spots(w, {{r.entity, ""}}, r.type, node)
}

@(private = "file")
mentions :: proc(c: ^Check, body: ^ast.Stmt, index: i32) -> bool {
	Search :: struct {
		c:     ^Check,
		index: i32,
		found: bool,
	}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		k := (^Search)(v.data)
		if ident, is_ident := node.derived.(^ast.Ident); is_ident && entity_at(k.c, ident.pos.offset) == k.index {
			k.found = true
		}
		return v
	}
	k := Search{c, index, false}
	v := ast.Visitor{visit, &k}
	ast.walk(&v, body)
	return k.found
}

// What happens at a return, or at the end of the body.
leave_proc :: proc(w: ^Walker, values: []Value, node: ^ast.Node) {
	strict_defers(w, 0)
	results := values
	if len(values) == 0 && len(w.p.results) > 0 && w.p.results[0].entity >= 0 {
		named := make([]Value, len(w.p.results))
		for r, i in w.p.results {
			named[i] = named_result(w, r, node)
		}
		results = named
	}
	for v, i in results {
		if i < len(w.p.results) && kind(w, w.p.results[i].type) != .Plain {
			return_value(w, v, &w.p.summary.results[i], node)
		}
	}
	for d in w.s.dead {
		if outside, ok := seen_outside(w, d); ok {
			add_effect(w, &w.p.summary.dead, outside)
		}
	}
}

@(private = "file")
return_value :: proc(w: ^Walker, v: Value, r: ^Result, node: ^ast.Node) {
	set :: proc(w: ^Walker, flag: ^bool) {
		if !flag^ {
			flag^ = true
			w.changed = true
		}
	}
	still_good(w, v, node)
	switch {
	case v.empty:
		return
	case v.fresh:
		set(w, &r.owned)
	case len(v.parts) > 0:
		for part in v.parts {
			if kind(w, part.type) != .Plain {
				return_value(w, part, r, node)
			}
		}
	case v.static && len(v.roots) == 0:
		set(w, &r.static)
	case:
		ours := len(v.src) > 0
		for p in v.src {
			ours &&= p.var >= 0 && param_index(w, p.var) < 0
			check_alive(w, p, node, true)
		}
		if ours {
			set(w, &r.owned)
			for p in v.src {
				mark_dead(w, p, "returned already") // so it cannot be two results
			}
			break
		}
		set(w, &r.borrowed)
		for root in v.roots {
			outside, ok := seen_outside(w, root)
			if !ok {
				no(w, node, "this points into %s, which is gone once %s returns", name_of(w, root), w.p.name)
			} else if outside not_in r.roots {
				r.roots[outside] = true
				w.changed = true
			}
		}
	}
	if r.owned && (r.borrowed || r.static) {
		no(w, node, "%s returns memory the caller must free on one way and memory it must not free on another", w.p.name)
	}
}
