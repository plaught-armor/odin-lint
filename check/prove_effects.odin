package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"

/*
What a loop or a procedure can change. After it, the prover forgets exactly that, so whatever is missing here would let
it prove something false. When in doubt a write counts as one to anywhere.
*/

// Where a written piece of memory hangs: on a variable, or on a field reached from it.
Root :: struct {
	base: i32, // an entity, or one of the two below
	path: string, // "a.b", through pointers too
}

ANYWHERE :: Root{-1, ""}
NEW_MEMORY :: Root{-2, ""} // made by the code itself, so nobody else has seen it
LONGEST_PATH :: 3

Write :: struct {
	heap:  string, // the type of the elements, "" for the variable `root.base` itself
	root:  Root,
	field: string, // only this one of a struct
	grows: bool, // by `append` and the like: the elements stay in their object or move to a new one
}

Effects :: struct {
	writes:  map[Write]bool,
	makes:   bool, // new objects
	globals: map[i32]bool, // that it reads or writes
	anything: bool, // all memory and all globals, by code that is not seen
	gives:   map[string]bool, // the types of what such code returned
	unknown: string, // why nothing can be said
}

Region :: struct {
	all:      ^Prove,
	c:        ^Check,
	effects:  ^Effects,
	declared: map[i32]^ast.Expr, // inside the region, with what they start as
	aliases:  map[i32]Write, // of `for &x in`: what a write to x is
	assigned: map[i32]bool, // set again after their declaration
	apart:    []Loan, // arguments whose own part is written to in another way
}

effects_in :: proc(all: ^Prove, c: ^Check, nodes: []^ast.Node, apart: []Loan = nil) -> Effects {
	effects: Effects
	r := Region{all = all, c = c, effects = &effects, apart = apart}
	collect := ast.Visitor{collect_declared, &r}
	for node in nodes {
		ast.walk(&collect, node)
	}
	visit := ast.Visitor{visit_effects, &r}
	for node in nodes {
		ast.walk(&visit, node)
	}
	return effects
}

@(private = "file")
declare :: proc(r: ^Region, name: ^ast.Expr, from: ^ast.Expr) {
	if ident, ok := name.derived.(^ast.Ident); ok && ident.name != "_" {
		r.declared[entity_at(r.c, ident.pos.offset)] = from
	}
}

@(private = "file")
collect_declared :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
	r := (^Region)(v.data)
	if node == nil || is_inactive(r.c, node) {
		return nil
	}
	#partial switch n in node.derived {
	case ^ast.Proc_Lit:
		return nil
	case ^ast.Value_Decl:
		for name, i in n.names {
			declare(r, name, len(n.values) == len(n.names) ? n.values[i] : nil)
		}
	case ^ast.Range_Stmt:
		collect_range(r, n)
	case ^ast.Assign_Stmt:
		for l in n.lhs {
			if ident, ok := ast.unparen_expr(l).derived.(^ast.Ident); ok {
				r.assigned[entity_at(r.c, ident.pos.offset)] = true
			}
		}
	}
	return v
}

@(private = "file")
collect_range :: proc(r: ^Region, n: ^ast.Range_Stmt) {
	for val, i in n.vals {
		name := val
		by_address := false
		if unary, ok := val.derived.(^ast.Unary_Expr); ok && unary.op.kind == .And {
			name, by_address = unary.expr, true
		}
		// What the elements lead to can be reached from what the loop goes over.
		declare(r, name, by_address && i == 0 ? n.expr : nil)
		ident, ok := name.derived.(^ast.Ident)
		if !by_address || i > 0 || !ok {
			continue
		}
		w := Write{root = ANYWHERE}
		type := type_in(r, n.expr)
		if type.kind == .Pointer {
			type = type.elem
		}
		if cut, is_part := cut_write(r, n.expr); is_part {
			w = cut
		} else if type.kind == .Slice {
			w = {heap = type.elem.name, root = root_of(r, n.expr)}
		} else {
			w, _ = write_to(r, n.expr)
		}
		r.aliases[entity_at(r.c, ident.pos.offset)] = w
	}
}

type_in :: proc(r: ^Region, e: ^ast.Expr) -> ^PType {
	#partial switch n in ast.unparen_expr(e).derived {
	case ^ast.Slice_Expr:
		type := type_in(r, n.expr)
		if type.kind == .Pointer {
			type = type.elem
		}
		if (type.kind == .Array || type.dynamic_array) && type.elem != nil {
			return ptype_of(&r.all.types, fmt.aprintf("[]%s", type.elem.name))
		}
		return type
	}
	return ptype_of(&r.all.types, type_of(r.c, e))
}

// What memory reached through the value of `e` belongs to.
root_of :: proc(r: ^Region, e: ^ast.Expr) -> Root {
	#partial switch n in e.derived {
	case ^ast.Paren_Expr:
		return root_of(r, n.expr)
	case ^ast.Deref_Expr:
		return root_of(r, n.expr)
	case ^ast.Ident:
		return outermost(r, {entity_at(r.c, n.pos.offset), ""})
	case ^ast.Selector_Expr:
		if ident, ok := n.expr.derived.(^ast.Ident); ok {
			if base, known := entity(r.c, entity_at(r.c, ident.pos.offset)); known && base.kind == .Import {
				return ANYWHERE
			}
		}
		return below(root_of(r, n.expr), n.field.name)
	case ^ast.Slice_Expr:
		return root_of(r, n.expr)
	case ^ast.Unary_Expr:
		if n.op.kind != .And {
			break
		}
		inner := ast.unparen_expr(n.expr)
		if index, ok := inner.derived.(^ast.Index_Expr); ok {
			raw := raw_of(r.c, index.expr)
			return root_of(r, raw != nil ? raw : index.expr)
		}
		return root_of(r, inner)
	case ^ast.Comp_Lit:
		return NEW_MEMORY
	case ^ast.Call_Expr:
		if callee, ok := callee_of(r.c, n); ok && callee.pkg == "runtime" && (callee.called == "make" || callee.called == "new") {
			return NEW_MEMORY
		}
	}
	return ANYWHERE
}

below :: proc(root: Root, name: string) -> Root {
	if root == ANYWHERE || root == NEW_MEMORY || strings.count(root.path, ".") + 2 > LONGEST_PATH {
		return ANYWHERE
	}
	return {root.base, root.path == "" ? name : fmt.aprintf("%s.%s", root.path, name)}
}

// Follows a variable of the region to what it was made from.
@(private = "file")
outermost :: proc(r: ^Region, root: Root) -> Root {
	from, inside := r.declared[root.base]
	if !inside {
		return root.base < 0 ? ANYWHERE : root
	}
	if alias, ok := r.aliases[root.base]; ok {
		return alias.heap == "" ? ANYWHERE : root_of(r, from)
	}
	if r.all.boxed[root.base] {
		return NEW_MEMORY
	}
	if from == nil {
		type := ptype_of(&r.all.types, entity_type(r.c, root.base))
		return type.dynamic_array && !r.assigned[root.base] ? NEW_MEMORY : ANYWHERE
	}
	return r.assigned[root.base] ? ANYWHERE : root_of(r, from)
}

// What a variable of an outer `for &x in` stands for, seen from a loop inside of it.
outer_alias :: proc(all: ^Prove, c: ^Check, n: ^ast.Range_Stmt) {
	effects: Effects
	r := Region{all = all, c = c, effects = &effects}
	collect_range(&r, n)
	for index, w in r.aliases {
		all.aliases[index] = w
	}
}

no_effects_known :: proc(r: ^Region, format: string, args: ..any) {
	if r.effects.unknown == "" {
		r.effects.unknown = fmt.aprintf(format, ..args)
	}
}

// What an assignment to `e` writes. `top` says that all of it is written, and not some part of an array in it.
write_to :: proc(r: ^Region, e: ^ast.Expr) -> (w: Write, top: bool) {
	#partial switch n in e.derived {
	case ^ast.Paren_Expr:
		return write_to(r, n.expr)
	case ^ast.Ident:
		index := entity_at(r.c, n.pos.offset)
		if alias, ok := r.aliases[index]; ok {
			return alias, is_all_of(r, index, alias)
		}
		if alias, ok := r.all.aliases[index]; ok && index not_in r.declared {
			if alias.heap != "" {
				alias.root = {index, ""}
			}
			return alias, is_all_of(r, index, alias)
		}
		return var_write(r, index), true
	case ^ast.Deref_Expr:
		if part, ok := named_write(r, n.expr); ok {
			return part, false
		}
		type := type_in(r, n.expr)
		if type.kind == .Pointer {
			return {heap = type.elem.name, root = root_of(r, n.expr)}, true
		}
	case ^ast.Selector_Expr:
		if part, ok := named_write(r, n.expr); ok {
			return part, false
		}
		type := type_in(r, n.expr)
		if type.kind == .Pointer {
			w, top = {heap = type.elem.name, root = root_of(r, n.expr)}, true
			type = type.elem
		} else {
			w, top = write_to(r, n.expr)
		}
		if top && w.field == "" && type.kind == .Struct {
			w.field = holding_field(r, type, n.field.name)
		}
		return w, false
	case ^ast.Index_Expr:
		raw := raw_of(r.c, n.expr)
		over := raw != nil ? raw : n.expr
		if part, ok := named_write(r, over); ok {
			return part, false
		}
		type := type_in(r, over)
		through := type.kind == .Pointer
		if through {
			type = type.elem
		}
		#partial switch type.kind {
		case .Slice:
			return {heap = type.elem.name, root = root_of(r, over)}, true
		case .Array:
			if through {
				return {heap = type.name, root = root_of(r, over)}, false
			}
			w, _ = write_to(r, over)
			return w, false
		}
	case ^ast.Matrix_Index_Expr:
		if type := type_in(r, n.expr); type.kind == .Pointer {
			return {heap = type.elem.name, root = root_of(r, n.expr)}, false
		}
		w, _ = write_to(r, n.expr)
		return w, false
	}
	no_effects_known(r, "what `%s` writes to is not clear", text_of(r.c, e))
	return
}

// Whether the variable of a `for &x in` is an element of a heap, and not a part of one.
@(private = "file")
is_all_of :: proc(r: ^Region, index: i32, alias: Write) -> bool {
	return alias.heap == ptype_of(&r.all.types, entity_type(r.c, index)).name
}

@(private = "file")
var_write :: proc(r: ^Region, index: i32) -> Write {
	if !r.all.boxed[index] {
		return {root = {index, ""}}
	}
	type := ptype_of(&r.all.types, entity_type(r.c, index))
	inside := index in r.declared
	return {heap = type.kind == .Array ? type.elem.name : type.name, root = inside ? NEW_MEMORY : {index, ""}}
}

// The field itself, or the one that it is in by `using`.
@(private = "file")
holding_field :: proc(r: ^Region, type: ^PType, name: string) -> string {
	holder := ""
	for f in type.fields {
		if f.name == name {
			return name
		}
		for g in f.type.fields {
			if g.name == name {
				holder = f.name
			}
		}
	}
	if holder == "" {
		no_effects_known(r, "the field `%s` comes from another struct", name)
	}
	return holder
}

add_write :: proc(r: ^Region, w: Write) {
	r.effects.writes[w] = true
}

@(private = "file")
visit_effects :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
	r := (^Region)(v.data)
	if node == nil || is_inactive(r.c, node) {
		return nil
	}
	#partial switch n in node.derived {
	case ^ast.Proc_Lit:
		return nil
	case ^ast.Ident:
		index := entity_at(r.c, n.pos.offset)
		if e := entity(r.c, index) or_else nil; e != nil && e.kind == .Variable && e.pkg != "" {
			r.effects.globals[index] = true
		}
	case ^ast.Assign_Stmt:
		for l in n.lhs {
			if ident, ok := l.derived.(^ast.Ident); ok && ident.name == "_" {
				continue
			}
			w, _ := write_to(r, l)
			add_write(r, w)
		}
	case ^ast.Value_Decl:
		for name in n.names {
			ident, ok := name.derived.(^ast.Ident)
			if ok && n.is_mutable && ident.name != "_" {
				r.effects.makes ||= r.all.boxed[entity_at(r.c, ident.pos.offset)]
				add_write(r, var_write(r, entity_at(r.c, ident.pos.offset)))
			}
		}
	case ^ast.Comp_Lit, ^ast.Basic_Lit:
		r.effects.makes = true
	case ^ast.Call_Expr:
		call_effects(r, n)
	case ^ast.Selector_Call_Expr:
		no_effects_known(r, "a call with `->`")
	}
	return v
}

@(private = "file")
call_effects :: proc(r: ^Region, call: ^ast.Call_Expr) {
	if name, known := intrinsic_name(r.all, r.c, call); known {
		intrinsic_effects(r, call, name)
		return
	}
	if u, unseen := unseen_call(r.all, r.c, call); unseen {
		unseen_effects(r, u, call)
		return
	}
	callee, ok := callee_of(r.c, call)
	if !ok {
		if !is_cast(r.c, call) {
			no_effects_known(r, "what `%s` calls is not known", text_of(r.c, call))
		}
		return
	}
	if info, known := r.all.procs[callee.entity]; known {
		if info.effects.unknown != "" {
			no_effects_known(r, "%s", info.effects.unknown)
		}
		r.effects.makes ||= info.effects.makes
		r.effects.anything ||= info.effects.anything
		for type in info.effects.gives {
			r.effects.gives[type] = true
		}
		if len(info.params) > 0 && info.params[info.variadic].variadic {
			r.effects.makes = true
			add_write(r, {heap = info.params[info.variadic].type.elem.name, root = NEW_MEMORY})
		}
		for w in info.effects.writes {
			add_callers_write(r, info, call, w)
		}
		for index in info.effects.globals {
			r.effects.globals[index] = true
		}
		lent_effects(r, info, call)
		return
	}
	if callee.pkg == "runtime" {
		runtime_effects(r, callee, call)
		return
	}
	r.effects.makes = true
}

// The effect of a procedure on its parameters, seen from the call.
@(private = "file")
add_callers_write :: proc(r: ^Region, info: ^PProc, call: ^ast.Call_Expr, w: Write) {
	n := w
	for param, i in info.params {
		if param.entity != w.root.base {
			continue
		}
		if is_to_copy(r, info, call, w, i) {
			return
		}
		arg := argument_of(info, call, i)
		if arg == nil {
			n.root = ANYWHERE
			break
		}
		n.root = root_of(r, arg)
		for name in strings.split(w.root.path, ".") {
			if name != "" {
				n.root = below(n.root, name)
			}
		}
	}
	add_write(r, n)
}

// Whether the arguments end with `..xs`.
is_spread :: proc(call: ^ast.Call_Expr) -> bool {
	return call.ellipsis.pos.line > 0
}

// The expression given for parameter `i`, nil when it is left out or takes any number of them.
argument_of :: proc(info: ^PProc, call: ^ast.Call_Expr, i: int) -> ^ast.Expr {
	for arg, j in call.args {
		if pair, named := arg.derived.(^ast.Field_Value); named {
			if ident, ok := pair.field.derived.(^ast.Ident); ok && ident.name == info.params[i].name {
				return pair.value
			}
		} else if j == i && (i < info.variadic || !info.params[info.variadic].variadic || is_spread(call) && i == info.variadic) {
			return arg
		}
	}
	return nil
}

@(private = "file")
runtime_effects :: proc(r: ^Region, callee: Callee, call: ^ast.Call_Expr) {
	r.effects.makes = true
	switch callee.called {
	case "append", "pop", "clear":
		if len(call.args) == 0 {
			break
		}
		target := type_in(r, call.args[0])
		if target.kind != .Pointer || !target.elem.dynamic_array {
			no_effects_known(r, "`%s` on `%s`", callee.called, target.name)
			return
		}
		root := root_of(r, call.args[0])
		add_write(r, grown_cell(r, call.args[0], target.elem, root))
		if callee.called == "append" {
			add_write(r, {heap = target.elem.elem.name, root = root, grows = true})
		}
	case "copy":
		target := type_in(r, call.args[0])
		if target.kind != .Slice {
			no_effects_known(r, "`copy` to `%s`", target.name)
			return
		}
		add_write(r, {heap = target.elem.name, root = NEW_MEMORY}) // for the copy of a part
		if cut, is_part := cut_write(r, call.args[0]); is_part {
			add_write(r, cut)
		} else {
			add_write(r, {heap = target.elem.name, root = root_of(r, call.args[0])})
		}
	case "card", "make", "new", "delete", "free", "assert", "panic", "ensure", "assertf", "panicf", "unimplemented":
	case:
		no_effects_known(r, "the prover does not know `%s`", callee.called)
	}
}

// The dynamic array itself, whose length changes.
@(private = "file")
grown_cell :: proc(r: ^Region, arg: ^ast.Expr, type: ^PType, root: Root) -> Write {
	if unary, ok := ast.unparen_expr(arg).derived.(^ast.Unary_Expr); ok && unary.op.kind == .And {
		w, _ := write_to(r, unary.expr)
		w.grows = true
		return w
	}
	if part, ok := named_write(r, arg); ok {
		part.grows = true
		return part
	}
	return {heap = type.name, root = root, grows = true}
}

is_cast :: proc(c: ^Check, call: ^ast.Call_Expr) -> bool {
	#partial switch n in ast.unparen_expr(call.expr).derived {
	case ^ast.Ident:
		e, ok := entity(c, entity_at(c, n.pos.offset))
		return ok && e.kind == .Type
	case ^ast.Selector_Expr:
		e, ok := entity(c, entity_at(c, n.field.pos.offset))
		return ok && e.kind == .Type
	case ^ast.Pointer_Type, ^ast.Array_Type, ^ast.Dynamic_Array_Type:
		return true
	}
	return false
}

// Calls that change nothing the program can see again.
is_harmless :: proc(callee: Callee) -> bool {
	switch callee.pkg {
	case "fmt", "log", "math", "time":
		return !strings.has_prefix(callee.name, "sb") && !strings.has_prefix(callee.name, "bprint") && !strings.has_prefix(callee.name, "wprint")
	case "linalg", "rand", "ease", "bits":
		for way in ([]string{"^", "[]", "[dynamic]", "map[", "proc("}) {
			if strings.contains(strings.trim_prefix(callee.type, "proc"), way) {
				return false // it may write there
			}
		}
		return !strings.contains(callee.type, "rawptr")
	}
	return false
}

// Works out the effects of all procedures. They call each other, so this goes round until nothing is added.
settle_effects :: proc(all: ^Prove) {
	for changed := true; changed; {
		changed = false
		for info in all.order {
			effects := effects_in(all, info.c, {info.lit.body})
			seen: Effects
			seen.makes, seen.unknown, seen.globals = effects.makes, effects.unknown, effects.globals
			seen.anything, seen.gives = effects.anything, effects.gives
			for w in effects.writes {
				if n, outside := seen_outside_of(all, info, w); outside {
					seen.writes[n] = true
				}
			}
			old := &info.effects
			more := len(seen.writes) != len(old.writes) || len(seen.globals) != len(old.globals) || len(seen.gives) != len(old.gives)
			more ||= seen.anything != old.anything
			if more || seen.makes != old.makes || (seen.unknown == "") != (old.unknown == "") {
				info.effects = seen
				changed = true
			}
		}
	}
}

@(private = "file")
seen_outside_of :: proc(all: ^Prove, info: ^PProc, w: Write) -> (n: Write, outside: bool) {
	if w.root == ANYWHERE {
		return w, true
	}
	if w.root == NEW_MEMORY {
		return w, false
	}
	for param in info.params {
		if param.entity == w.root.base {
			return w, w.heap != ""
		}
	}
	e := entity(info.c, w.root.base) or_else nil
	return w, e != nil && e.kind == .Variable && e.pkg != ""
}

// Forgets what the effects may have changed. `before` is how things were.
havoc :: proc(p: ^Prover, effects: ^Effects, node: ^ast.Node) {
	if effects.unknown != "" {
		refuse_proof(p, node, "what `%s` changes is not known: %s", short_text(p, node), effects.unknown)
		return
	}
	before := copy_pstate(p.state)
	if effects.makes {
		next := unknown_term(p, "Int", "next")
		fact(p, fmt.aprintf("(<= %s %s)", before.next, next))
		p.state.next = next
	}
	if effects.anything {
		havoc_all(p)
	}
	for heap in effects.anything ? nil : heaps_written(effects) {
		havoc_heap(p, effects, ptype_of(p.types, heap), &before)
	}
	fields: map[i32][dynamic]string
	for w in effects.writes {
		if w.heap == "" && (w.root.base in p.state.vars || is_global(p, w.root.base)) {
			if w.root.base not_in fields {
				fields[w.root.base] = {}
			}
			append(&fields[w.root.base], w.field)
		}
	}
	for index in sorted_keys(fields) {
		old := p.state.vars[index] or_else first_global(p, p.state.epoch, index)
		hint := (entity(p.c, index) or_else nil) == nil ? "k" : entity(p.c, index).name
		p.state.vars[index] = forgotten(p, old, fields[index][:], hint)
	}
}

sorted_keys :: proc(m: map[$K]$V) -> []K {
	keys: [dynamic]K
	for k in m {
		append(&keys, k)
	}
	slice.sort(keys[:])
	return keys[:]
}

@(private = "file")
sorted_writes :: proc(effects: ^Effects) -> []Write {
	writes: [dynamic]Write
	for w in effects.writes {
		append(&writes, w)
	}
	slice.sort_by(writes[:], proc(a, b: Write) -> bool {
		if a.root.base != b.root.base {
			return a.root.base < b.root.base
		}
		if a.root.path != b.root.path {
			return a.root.path < b.root.path
		}
		return a.field < b.field || a.field == b.field && !a.grows && b.grows
	})
	return writes[:]
}

@(private = "file")
heaps_written :: proc(effects: ^Effects) -> []string {
	names: map[string]bool
	for w in effects.writes {
		if w.heap != "" {
			names[w.heap] = true
		}
	}
	return sorted_keys(names)
}

// The value with some of its fields unknown, or all of it.
@(private = "file")
forgotten :: proc(p: ^Prover, old: Val, fields: []string, hint: string) -> Val {
	if old.type.kind != .Struct || slice.contains(fields, "") {
		return unknown_val(p, old.type, hint)
	}
	term := old.term
	for f, i in old.type.fields {
		if slice.contains(fields, f.name) {
			term = name_term(p, old.type.sort, with_field(old.type, term, i, unknown_val(p, f.type, f.name).term), hint)
		}
	}
	return {term = term, type = old.type}
}

@(private = "file")
Hit :: struct {
	kind:   enum {
		All,
		Object, // the elements may have moved
		Cell,
		Row,
	},
	object: string,
	index:  string, // Cell
	low:    string, // Row
	high:   string,
	fields: [dynamic]string,
}

@(private = "file")
havoc_heap :: proc(p: ^Prover, effects: ^Effects, elem: ^PType, before: ^PState) {
	hits: [dynamic]Hit
	fresh, frame := false, strings.builder_make()
	for w in sorted_writes(effects) {
		if w.heap != elem.name {
			continue
		}
		if w.root == NEW_MEMORY {
			fresh = true
			continue
		}
		hit := hit_of(p, effects, w, elem, before)
		if hit.kind == .All {
			p.state.heaps[elem.name] = unknown_term(p, heap_sort(elem), "heap")
			return
		}
		if hit.kind == .Object {
			fresh = true
			fmt.sbprintf(&frame, " (not (= o %s))", hit.object)
			continue
		}
		merged := false
		for &old in hits {
			if old.kind == hit.kind && old.object == hit.object && old.index == hit.index && old.low == hit.low && old.high == hit.high {
				append(&old.fields, ..hit.fields[:])
				merged = true
			}
		}
		if !merged {
			append(&hits, hit)
		}
	}
	if fresh {
		old := heap_of(p, elem)
		heap := unknown_term(p, heap_sort(elem), "heap")
		// Objects made since keep nothing, the older ones stay as they were.
		write(
			p, "(assert (forall ((o Int)) (! (=> (and (< o %s)%s) (= (select %s o) (select %s o))) :pattern ((select %s o)))))",
			before.next, strings.to_string(frame), heap, old, heap,
		)
		p.state.heaps[elem.name] = heap
	}
	for hit in hits {
		havoc_hit(p, hit, elem)
	}
}

@(private = "file")
havoc_hit :: proc(p: ^Prover, hit: Hit, elem: ^PType) {
	heap := heap_of(p, elem)
	old_row := name_term(p, fmt.aprintf("(Array Int %s)", elem.sort), fmt.aprintf("(select %s %s)", heap, hit.object), "row")
	if hit.kind == .Cell {
		old := Val{term = fmt.aprintf("(select %s %s)", old_row, hit.index), type = elem}
		cell := forgotten(p, old, hit.fields[:], "cell")
		set_heap(p, elem, fmt.aprintf("(store %s %s (store %s %s %s))", heap, hit.object, old_row, hit.index, cell.term))
		return
	}
	row := unknown_term(p, fmt.aprintf("(Array Int %s)", elem.sort), "row")
	write(
		p, "(assert (forall ((i Int)) (! (=> (not (and (<= %s i) (< i %s))) (= (select %s i) (select %s i))) :pattern ((select %s i)))))",
		hit.low, hit.high, row, old_row, row,
	)
	if elem.kind == .Struct && !slice.contains(hit.fields[:], "") {
		for f in elem.fields {
			if !slice.contains(hit.fields[:], f.name) {
				name := field_name(elem, f.name)
				write(
					p, "(assert (forall ((i Int)) (! (= (%s (select %s i)) (%s (select %s i))) :pattern ((select %s i)))))",
					name, row, name, old_row, row,
				)
			}
		}
	}
	set_heap(p, elem, fmt.aprintf("(store %s %s %s)", heap, hit.object, row))
}

// Which part of the heap a write reaches. The root is looked up as it was before.
@(private = "file")
hit_of :: proc(p: ^Prover, effects: ^Effects, w: Write, elem: ^PType, before: ^PState) -> (hit: Hit) {
	if w.root == ANYWHERE || (w.root.base not_in before.vars && w.root.base not_in p.places && !is_global(p, w.root.base)) {
		return
	}
	state := p.state
	p.state = before^
	defer p.state = state
	moves, known := root_moves(p, effects, w)
	place := var_place(p, w.root.base)
	for name in strings.split(w.root.path, ".") {
		if name == "" || !known {
			continue
		}
		place, known = step_to(p, place, name)
	}
	if !known || moves == .Anywhere {
		return
	}
	append(&hit.fields, w.field)
	if place.type.kind == .Pointer && place.type.elem != elem {
		place, known = target_place(p, place)
	}
	type := place.type
	switch {
	case place.kind == .Row && len(place.path) == 0 && type.elem == elem:
		hit.kind, hit.object, hit.low, hit.high = .Row, place.object, "0", fmt.aprint(type.count)
	case place.kind == .Heap && len(place.path) == 0 && type == elem:
		hit.kind, hit.object, hit.index = .Cell, place.object, place.index
	case place.kind == .Heap && place.from == elem:
		hit.kind, hit.object, hit.index = .Cell, place.object, place.index
		hit.fields[0] = first_field(place)
	case type.kind == .Pointer && type.elem == elem:
		ptr := name_term(p, "Ptr", read_place(p, place, nil).term, "ptr")
		hit.kind, hit.object, hit.index = .Cell, fmt.aprintf("(p_obj %s)", ptr), fmt.aprintf("(p_idx %s)", ptr)
	case type.kind == .Slice && type.elem == elem:
		s := name_term(p, "Slice", read_place(p, place, nil).term, "slice")
		hit.kind, hit.object = .Row, fmt.aprintf("(s_obj %s)", s)
		hit.low = type.dynamic_array ? "0" : fmt.aprintf("(s_off %s)", s)
		hit.high = fmt.aprintf("(+ %s (s_len %s))", hit.low, s)
	case:
		return {}
	}
	if moves == .Grows || w.grows {
		// Only the elements of a dynamic array move. A cell that holds one stays where it is.
		if hit.kind == .Row {
			hit.kind = .Object
		}
	}
	return
}

// The place behind a pointer, without asking whether it is nil: a write to nil has been refused by then.
@(private = "file")
target_place :: proc(p: ^Prover, place: PPlace) -> (PPlace, bool) {
	ptr := name_term(p, "Ptr", read_place(p, place, nil).term, "ptr")
	elem := place.type.elem
	return {kind = .Heap, object = fmt.aprintf("(p_obj %s)", ptr), index = fmt.aprintf("(p_idx %s)", ptr), from = elem, type = elem}, true
}

@(private = "file")
step_to :: proc(p: ^Prover, from: PPlace, name: string) -> (place: PPlace, ok: bool) {
	place = from
	if place.type.kind == .Pointer {
		place, _ = target_place(p, place)
	}
	for f, i in place.type.fields {
		if f.name == name {
			return with_step(place, {from = place.type, field = i}, f.type), true
		}
	}
	return
}

@(private = "file")
Moves :: enum {
	Stays,
	Grows,
	Anywhere,
}

// The field that a part of a struct is in, "" when it is not in one.
@(private = "file")
first_field :: proc(place: PPlace) -> string {
	if len(place.path) == 0 || place.path[0].from.kind != .Struct {
		return ""
	}
	step := place.path[0]
	return step.from.fields[step.field].name
}

// Whether the code changes the way to the root while it runs.
@(private = "file")
root_moves :: proc(p: ^Prover, effects: ^Effects, write: Write) -> (moves: Moves, known: bool) {
	root := write.root
	type := var_place(p, root.base).type
	path := strings.split(root.path, ".")
	if root.path == "" {
		path = {}
	}
	first := len(path) > 0 ? path[0] : ""
	if place, is_part := p.places[root.base]; is_part {
		if owner := place.kind == .Row ? place.type.elem : place.from; root.path != "" || owner.name != write.heap {
			field := len(place.path) == 0 ? first : first_field(place)
			moves = max(moves, written_cell(effects, owner, field, len(path) <= 1))
		}
	} else if p.all.boxed[root.base] {
		moves = max(moves, written_cell(effects, type, first, len(path) <= 1))
	} else {
		for w in effects.writes {
			if w.heap == "" && w.root.base == root.base && (w.field == "" || first == "" || w.field == first) {
				moves = max(moves, w.grows && len(path) <= 1 ? .Grows : .Anywhere)
			}
		}
	}
	for name, i in path {
		if type.kind == .Pointer {
			type = type.elem
			moves = max(moves, written_cell(effects, type, name, i == len(path) - 1))
		}
		found := false
		for f in type.fields {
			if f.name == name {
				type, found = f.type, true
				break
			}
		}
		if !found {
			return .Anywhere, false
		}
	}
	if type.kind == .Pointer && type.elem.name != write.heap {
		// What it points to leads on to what is written.
		moves = max(moves, written_cell(effects, type.elem, "", true))
	}
	return moves, true
}

@(private = "file")
written_cell :: proc(effects: ^Effects, type: ^PType, field: string, last: bool) -> (moves: Moves) {
	if type.kind == .Array {
		return .Stays // it holds its elements itself
	}
	for w in effects.writes {
		if w.heap == type.name && (w.field == "" || field == "" || w.field == field) {
			moves = max(moves, w.grows && last ? .Grows : .Anywhere)
		}
	}
	return
}
