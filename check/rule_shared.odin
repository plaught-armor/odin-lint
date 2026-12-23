/*
shared: data that a thread procedure and other code both touch, at least one of them writing, with nothing between.

A thread procedure is one handed to `core:thread` (`create`, `run*`, `create_and_start*`, `pool_add_task`) and
written in the same file. What it shares is package variables, `@(static)` variables and whatever the pointers handed
to it reach by name. The other side is the code that started it, from the start to the join, or the code that joins it
elsewhere in the file, up to the join. Calls to procedures in the file are followed on both sides.

A pair of accesses is fine when both are atomic, when both hold a lock, or when something could put one before the
other: a semaphore, channel, event, barrier or atomic that one side sets after its access and the other side waits for
before its own. Several threads running one procedure are checked against each other for `x += 1` and `append` only.
One piece of data is reported once for each thread procedure.

Not seen, and so silent:
  - threads and accesses in other files, and code that neither starts nor joins the thread
  - elements reached by an index, and pointers kept in data the thread was handed unless the starter stored them
  - whether both sides hold the same lock, and a write under a shared (reader) lock
  - whether a signal that could order two accesses really does. A call to code this does not see counts as one
*/
package odin_lint

import "core:fmt"
import "core:hash"
import "core:odin/ast"
import "core:slice"
import "core:strings"
import tf "core:odin/tool-format"

SHARED_DEPTH :: 12 // calls followed inside each other
SHARED_EVENTS :: 200_000 // a walk longer than this is given up, and reports nothing

// What the file says before any procedure runs.
Shared_File :: struct {
	c:        ^Check,
	anchor:   i32, // facts of this rule hang on this entity, which no call can write
	lits:     map[int]^ast.Proc_Lit, // offset of a procedure's name to its literal
	names:    map[^ast.Proc_Lit]string,
	adjusts:  map[int]bool, // offsets of targets of `+=` and the like
	scopes:   map[int]Shared_Span, // offset of a call to what is left of its block
	branches: [dynamic]Shared_Branch,
	started:  [dynamic]^Shared_Window, // every window of every walk
	reported: map[[2]int]bool, // data and thread procedure
}

Shared_Span :: struct {
	low, high: int,
}

// Code that runs only when `cond` came out as `value`.
Shared_Branch :: struct {
	using span: Shared_Span,
	cond:       ^ast.Expr,
	value:      bool,
	loop:       bool, // the body of a `for`
	clause:     bool, // a `case`
}

// One part of a condition known to be true or false where an access is.
Shared_Known :: struct {
	expr:   ^ast.Expr,
	value:  bool,
	loop:   bool,
	clause: bool,
	flag:   string, // what it loads atomically, "" if it does not
}

Shared_Access :: struct {
	node:   ^ast.Expr,
	place:  Place,
	at:     int,
	write:  bool,
	adjust: bool, // reads and writes in one statement
	atomic: bool,
	global: bool,
	locks:  []string,
	known:  []Shared_Known,
	open:   []Shared_Open,
}

// A window that was open at an access.
Shared_Open :: struct {
	window: int,
	since:  int,
	fresh:  bool, // what the thread was handed has been replaced since
}

Shared_Sync_Kind :: enum {
	Signal, // semaphore, channel, event, barrier, condition, unknown call
	Mutex,
	Atomic,
}

Shared_Stored :: enum {
	Unknown,
	False,
	True,
}

// One synchronising operation and all the times it ran. `name` is the last name of what it works on, "" when unknown.
Shared_Sync :: struct {
	name:    string,
	kind:    Shared_Sync_Kind,
	acquire: bool,
	release: bool,
	stored:  Shared_Stored,
}

// Where a pointer leads. `known` is false when it led to different places.
Shared_Target :: struct {
	place: Place,
	known: bool,
}

Shared_Binding :: struct {
	place:  Place, // in the thread procedure
	target: Place, // in the code that starts it
}

Shared_Holder :: enum {
	Unknown, // kept somewhere this cannot name
	Named,
	Nobody, // `thread.run`: it cannot be joined
}

// One start of a thread, and the time from it to the join.
Shared_Window :: struct {
	call:       ^ast.Call_Expr,
	lit:        ^ast.Proc_Lit,
	bindings:   [dynamic]Shared_Binding,
	holder:     Shared_Holder,
	handle:     Place, // what the thread pointer points to, or the pool
	leaf:       i32, // the variable or field that keeps the handle
	known:      []Shared_Known,
	objects:    [dynamic]Place,
	thread:     ^Shared_Walk,
	since:      int,
	again:      bool, // started again while still running
	again_same: bool, // and handed the same data
	closed:     bool, // some path closed it already
	beside:     [dynamic]Shared_Open, // other windows open when this one opened
}

// Everything one side does, in order, with the procedures it calls written out in place.
Shared_Walk :: struct {
	file:     ^Shared_File,
	creator:  bool,
	objects:  [dynamic]Place, // what the thread was handed
	accesses: [dynamic]Shared_Access,
	syncs:    map[Shared_Sync][dynamic]int,
	clock:    int,
	events:   int,
	windows:  [dynamic]^Shared_Window,
	waiting:  [dynamic]^Shared_Window, // created, or added to a pool, and not started
	idle:     map[Place]bool, // pools set up and not started
	stack:    [dynamic]^ast.Proc_Lit,
	seen:     map[u64]Shared_Exit,
	starters: map[^ast.Proc_Lit]bool, // procedures that started a thread
	outcomes: map[i32]bool, // variables that hold what such a procedure returned
	ends:     [dynamic]Shared_End, // joins of threads this walk did not start
}

Shared_End :: struct {
	handle: Place,
	leaf:   i32,
}

// What a followed call left behind, for when the same call comes again.
Shared_Exit :: struct {
	state:    State,
	from, to: int,
}

// One procedure being run. The flow must stay first: events are cast back.
Shared_Flow :: struct {
	using flow: Flow,
	walk:       ^Shared_Walk,
	points:     map[Place]Shared_Target,
	guards:     [dynamic]Shared_Guard,
	locks:      []string, // held by the callers through a guard
	known:      []Shared_Known, // at the call that got here
	exits:      [dynamic]State,
}

Shared_Guard :: struct {
	using span: Shared_Span,
	name:       string,
}

SHARED_OPEN :: 1
SHARED_CLOSED :: 2

rule_shared :: proc(c: ^Check) {
	anchor := shared_anchor(c)
	if anchor < 0 {
		return
	}
	file := Shared_File {
		c      = c,
		anchor = anchor,
	}
	shared_index(&file)
	stops: [dynamic]^Shared_Walk
	for p in c.procs {
		if is_inactive(c, p.lit) {
			continue
		}
		walk := shared_walk_root(&file, p.lit, nil)
		shared_judge(walk)
		if len(walk.windows) == 0 && len(walk.ends) > 0 {
			append(&stops, walk)
		}
	}
	for walk in stops {
		shared_judge_stop(&file, walk)
	}
}

// An import the file uses, or -1 when it does not import `core:thread` and so starts nothing.
shared_anchor :: proc(c: ^Check) -> i32 {
	starts := false
	for decl in c.file.imports {
		starts ||= strings.trim(decl.relpath.text, "\"`") == "core:thread"
	}
	for i := 1; starts && i < len(c.exported.uses); i += 2 {
		index := c.exported.uses[i]
		if e, ok := entity(c, index); ok && e.kind == .Import && e.pkg == "" {
			return index
		}
	}
	return -1
}

// --- what the file says ---

shared_index :: proc(file: ^Shared_File) {
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		file := (^Shared_File)(v.data)
		#partial switch n in node.derived {
		case ^ast.Value_Decl:
			shared_index_names(file, n)
		case ^ast.Assign_Stmt:
			for target in n.lhs {
				file.adjusts[target.pos.offset] ||= n.op.kind != .Eq
			}
		case ^ast.Block_Stmt:
			shared_index_block(file, n.stmts, n.end.offset)
		case ^ast.Case_Clause:
			shared_index_block(file, n.body, n.end.offset)
			for value in n.list {
				append(&file.branches, Shared_Branch{shared_span(n), value, true, false, true})
			}
		case ^ast.If_Stmt:
			shared_index_if(file, n)
		case ^ast.For_Stmt:
			if n.cond != nil {
				append(&file.branches, Shared_Branch{shared_span(n.body), n.cond, true, true, false})
			}
		}
		return v
	}
	v := ast.Visitor{visit, file}
	for decl in file.c.file.decls {
		ast.walk(&v, decl)
	}
}

shared_span :: proc(node: ^ast.Node) -> Shared_Span {
	return {node.pos.offset, node.end.offset}
}

shared_index_names :: proc(file: ^Shared_File, decl: ^ast.Value_Decl) {
	for value, i in decl.values {
		lit, is_lit := value.derived.(^ast.Proc_Lit)
		if !is_lit || lit.body == nil || i >= len(decl.names) || decl.is_mutable {
			continue
		}
		if name, ok := decl.names[i].derived.(^ast.Ident); ok {
			file.lits[name.pos.offset] = lit
			file.names[lit] = name.name
		}
	}
}

// Notes what is left of the block after each call in it, and after each `if` that leaves the block.
shared_index_block :: proc(file: ^Shared_File, stmts: []^ast.Stmt, end: int) {
	for stmt in stmts {
		rest := Shared_Span{stmt.end.offset, end}
		#partial switch s in stmt.derived {
		case ^ast.Expr_Stmt:
			file.scopes[s.expr.pos.offset] = rest
		case ^ast.If_Stmt:
			if s.else_stmt == nil && shared_leaves(s.body) {
				append(&file.branches, Shared_Branch{rest, s.cond, false, false, false})
			}
		}
	}
}

shared_index_if :: proc(file: ^Shared_File, s: ^ast.If_Stmt) {
	file.scopes[s.cond.pos.offset] = {s.cond.end.offset, s.end.offset}
	append(&file.branches, Shared_Branch{shared_span(s.body), s.cond, true, false, false})
	if s.else_stmt != nil {
		append(&file.branches, Shared_Branch{shared_span(s.else_stmt), s.cond, false, false, false})
	}
}

shared_leaves :: proc(body: ^ast.Stmt) -> bool {
	block, ok := body.derived.(^ast.Block_Stmt)
	if !ok || len(block.stmts) == 0 {
		return false
	}
	#partial switch last in block.stmts[len(block.stmts) - 1].derived {
	case ^ast.Return_Stmt:
		return true
	case ^ast.Branch_Stmt:
		return last.tok.kind != .Fallthrough
	}
	return false
}

// --- conditions ---

// Everything known to be true or false at `offset`, the callers' conditions included.
shared_known_at :: proc(s: ^Shared_Flow, offset: int) -> []Shared_Known {
	out: [dynamic]Shared_Known
	append(&out, ..s.known)
	for branch in s.walk.file.branches {
		inside := branch.low <= offset && offset < branch.high && branch.low >= s.lit.pos.offset
		if inside {
			shared_split(s, &out, branch.cond, {value = branch.value, loop = branch.loop, clause = branch.clause})
		}
	}
	return out[:]
}

// Splits `a && !b` into what it says about `a` and about `b`.
shared_split :: proc(s: ^Shared_Flow, out: ^[dynamic]Shared_Known, cond: ^ast.Expr, as: Shared_Known) {
	expr := ast.unparen_expr(cond)
	known := as
	#partial switch e in expr.derived {
	case ^ast.Unary_Expr:
		if e.op.kind == .Not {
			known.value = !as.value
			shared_split(s, out, e.expr, known)
			return
		}
	case ^ast.Binary_Expr:
		if e.op.kind == (as.value ? .Cmp_And : .Cmp_Or) {
			shared_split(s, out, e.left, as)
			shared_split(s, out, e.right, as)
			return
		}
	case ^ast.Call_Expr:
		callee := callee_of(s.c, e) or_else {}
		if strings.has_prefix(callee.name, "atomic_load") && len(e.args) > 0 {
			known.flag = shared_name(s, e.args[0])
		}
	}
	known.expr = expr
	append(out, known)
}

// True where a condition says that the thread did not start: `if t == nil`, `if !started`.
shared_failed :: proc(walk: ^Shared_Walk, known: []Shared_Known) -> bool {
	for k in known {
		if shared_says_failed(walk, k) {
			return true
		}
	}
	return false
}

shared_says_failed :: proc(walk: ^Shared_Walk, k: Shared_Known) -> bool {
	c := walk.file.c
	#partial switch e in k.expr.derived {
	case ^ast.Ident:
		return !k.value && walk.outcomes[entity_at(c, e.pos.offset)]
	case ^ast.Call_Expr:
		lit := shared_lit_called(walk.file, e) or_else nil
		return !k.value && lit in walk.starters
	case ^ast.Binary_Expr:
		if e.op.kind != .Cmp_Eq && e.op.kind != .Not_Eq || text_of(c, e.right) != "nil" {
			return false
		}
		is_nil := k.value == (e.op.kind == .Cmp_Eq)
		if shared_base_type(type_of(c, e.left)) == "Thread" {
			return is_nil
		}
		ident, ok := e.left.derived.(^ast.Ident)
		return ok && !is_nil && walk.outcomes[entity_at(c, ident.pos.offset)] // an error value
	}
	return false
}

// True when a start and an access hang on different conditions, which may well exclude each other.
shared_unrelated :: proc(start, access: []Shared_Known) -> bool {
	return shared_has_other(start, access) && shared_has_other(access, start)
}

shared_has_other :: proc(mine, others: []Shared_Known) -> bool {
	for k in mine {
		if !k.loop && !shared_is_known(k, others) && !shared_is_nil_check(k) {
			return true
		}
	}
	return false
}

shared_is_known :: proc(k: Shared_Known, among: []Shared_Known) -> bool {
	for other in among {
		if other.expr == k.expr && other.value == k.value {
			return true
		}
	}
	return false
}

// A comparison with nil only guards a pointer, so it does not make a start conditional.
shared_is_nil_check :: proc(k: Shared_Known) -> bool {
	e := k.expr.derived.(^ast.Binary_Expr) or_return
	right := e.right.derived.(^ast.Ident) or_return
	return right.name == "nil"
}

// --- places ---

// The place an expression names, with every pointer on the way replaced by what it points to.
shared_object :: proc(s: ^Shared_Flow, expr: ^ast.Expr) -> (place: Place, ok: bool) {
	if expr == nil {
		return
	}
	#partial switch e in expr.derived {
	case ^ast.Paren_Expr:
		return shared_object(s, e.expr)
	case ^ast.Ident:
		return variable_at(s.c, e.pos.offset)
	case ^ast.Deref_Expr:
		return shared_pointee(s, e.expr)
	case ^ast.Selector_Expr:
		if is_package(s.c, e.expr) {
			return variable_at(s.c, e.field.pos.offset)
		}
		base: Place
		if is_pointer(type_of(s.c, e.expr)) {
			base = shared_pointee(s, e.expr) or_return
		} else {
			base = shared_object(s, e.expr) or_return
		}
		return shared_extend(base, ".", e.field.name), true
	}
	return
}

// The place a pointer leads to.
shared_pointee :: proc(s: ^Shared_Flow, expr: ^ast.Expr) -> (place: Place, ok: bool) {
	if expr == nil {
		return
	}
	#partial switch e in expr.derived {
	case ^ast.Paren_Expr:
		return shared_pointee(s, e.expr)
	case ^ast.Field_Value:
		return shared_pointee(s, e.value)
	case ^ast.Type_Cast:
		return shared_pointee(s, e.expr)
	case ^ast.Auto_Cast:
		return shared_pointee(s, e.expr)
	case ^ast.Unary_Expr:
		if e.op.kind == .And {
			return shared_object(s, e.expr)
		}
	case ^ast.Call_Expr:
		if _, is_call := callee_of(s.c, e); !is_call && len(e.args) == 1 && shared_is_type(s.c, e.expr) {
			return shared_pointee(s, e.args[0])
		}
	case ^ast.Ident, ^ast.Selector_Expr, ^ast.Deref_Expr:
		holder := shared_object(s, expr) or_return
		if target, found := s.points[holder]; found {
			return target.place, target.known
		}
		return shared_extend(holder, "^"), true
	}
	return
}

shared_is_type :: proc(c: ^Check, expr: ^ast.Expr) -> bool {
	#partial switch e in ast.unparen_expr(expr).derived {
	case ^ast.Pointer_Type, ^ast.Multi_Pointer_Type:
		return true
	case ^ast.Ident:
		named, ok := entity(c, entity_at(c, e.pos.offset))
		return ok && named.kind == .Type
	case ^ast.Selector_Expr:
		return shared_is_type(c, e.field)
	}
	return false
}

shared_extend :: proc(place: Place, parts: ..string) -> Place {
	return {place.entity, strings.concatenate({place.path, strings.concatenate(parts)})}
}

// True when `inner` is `outer` or a field of it, however deep. What a pointer in it leads to is something else.
shared_contains :: proc(outer, inner: Place) -> bool {
	if outer.entity != inner.entity || !strings.has_prefix(inner.path, outer.path) {
		return false
	}
	rest := inner.path[len(outer.path):]
	return rest == "" || rest[0] == '.' && !strings.contains(rest, "^")
}

shared_overlap :: proc(a, b: Place) -> bool {
	return shared_contains(a, b) || shared_contains(b, a)
}

// Package variables and static ones, thread-local ones apart.
shared_is_global :: proc(c: ^Check, index: i32) -> bool {
	e, ok := entity(c, index)
	if !ok || e.kind != .Variable {
		return false
	}
	is_global := e.pkg != "" && !shared_is_inside(c, e)
	for attribute in e.attributes {
		switch attribute.name {
		case "thread_local":
			return false
		case "static":
			is_global = true
		}
	}
	return is_global
}

// True for what a procedure of this file declares. `for &x in` gives `x` a package, as if it were a package variable.
shared_is_inside :: proc(c: ^Check, e: ^tf.Entity) -> bool {
	if e.file != c.exported.file {
		return false
	}
	for p in c.procs {
		if p.lit.pos.offset <= e.offset && e.offset < p.lit.end.offset {
			return true
		}
	}
	return false
}

// The last name in an expression: what a lock or flag is called. "" when it cannot be told.
shared_name :: proc(s: ^Shared_Flow, expr: ^ast.Expr) -> string {
	#partial switch e in ast.unparen_expr(expr).derived {
	case ^ast.Unary_Expr:
		return shared_name(s, e.expr)
	case ^ast.Deref_Expr:
		return shared_name(s, e.expr)
	case ^ast.Index_Expr:
		return shared_name(s, e.expr)
	case ^ast.Selector_Expr:
		return e.field.name
	case ^ast.Ident:
		if !is_pointer(type_of(s.c, expr)) {
			return e.name
		}
		target := shared_pointee(s, expr) or_else {}
		return shared_place_name(s.c, target)
	}
	return ""
}

shared_place_name :: proc(c: ^Check, place: Place) -> string {
	if strings.has_suffix(place.path, "^") {
		return ""
	}
	if dot := strings.last_index_byte(place.path, '.'); dot >= 0 {
		return place.path[dot + 1:]
	}
	if e, ok := entity(c, place.entity); ok && place.path == "" {
		return e.name
	}
	return ""
}

// The variable or field an expression ends in.
shared_leaf :: proc(c: ^Check, expr: ^ast.Expr) -> i32 {
	if expr == nil {
		return -1
	}
	#partial switch e in expr.derived {
	case ^ast.Paren_Expr:
		return shared_leaf(c, e.expr)
	case ^ast.Unary_Expr:
		return shared_leaf(c, e.expr)
	case ^ast.Deref_Expr:
		return shared_leaf(c, e.expr)
	case ^ast.Ident:
		return entity_at(c, e.pos.offset)
	case ^ast.Selector_Expr:
		return entity_at(c, e.field.pos.offset)
	}
	return -1
}

// "^[4]Mutex" gives "Mutex", "Chan($T=int)" gives "Chan".
shared_base_type :: proc(type: string) -> string {
	t := type
	for {
		stripped := strings.trim_left(t, "^")
		if element := element_type(stripped); element != "" {
			stripped = element
		}
		if len(stripped) == len(t) {
			break
		}
		t = stripped
	}
	if open := strings.index_byte(t, '('); open > 0 {
		t = t[:open]
	}
	return t
}

// Types made to be touched from several threads, and thread handles, which only the starter reads.
shared_is_safe_type :: proc(type: string) -> bool {
	switch shared_base_type(type) {
	case "Mutex", "RW_Mutex", "Recursive_Mutex", "Ticket_Mutex", "Benaphore", "Recursive_Benaphore", "Atomic_Mutex":
		return true
	case "Atomic_RW_Mutex", "Atomic_Recursive_Mutex", "Atomic_Cond", "Atomic_Sema", "Cond", "Sema", "Futex", "Once":
		return true
	case "Wait_Group", "Barrier", "Auto_Reset_Event", "One_Shot_Event", "Parker", "Chan", "Raw_Chan":
		return true
	case "Thread", "Pool", "Task":
		return true
	}
	return false
}

// --- walking ---

// Runs a procedure as the side that starts threads. With `running`, that thread already runs when it is called.
shared_walk_root :: proc(file: ^Shared_File, lit: ^ast.Proc_Lit, running: ^Shared_Window) -> ^Shared_Walk {
	walk := new(Shared_Walk)
	walk.file = file
	walk.creator = true
	append(&walk.stack, lit)
	s := shared_flow(walk, lit)
	if running != nil {
		shared_open(&s, running)
	}
	exec(&s, lit.body)
	return walk
}

shared_walk_thread :: proc(s: ^Shared_Flow, window: ^Shared_Window) -> ^Shared_Walk {
	walk := new(Shared_Walk)
	walk.file = s.walk.file
	walk.objects = window.objects
	append(&walk.stack, window.lit)
	inner := shared_flow(walk, window.lit)
	inner.points = shared_copy_points(s.points)
	for binding in window.bindings {
		inner.points[binding.place] = {binding.target, true}
	}
	exec(&inner, window.lit.body)
	return walk
}

shared_flow :: proc(walk: ^Shared_Walk, lit: ^ast.Proc_Lit) -> Shared_Flow {
	return {flow = {c = walk.file.c, on_event = shared_event, lit = lit}, walk = walk}
}

shared_copy_points :: proc(points: map[Place]Shared_Target) -> map[Place]Shared_Target {
	out: map[Place]Shared_Target
	for place, target in points {
		out[place] = target
	}
	return out
}

shared_event :: proc(f: ^Flow, e: Event) {
	s := (^Shared_Flow)(f)
	s.walk.events += 1
	if s.walk.events > SHARED_EVENTS {
		s.state.dead = true
		return
	}
	switch e.kind {
	case .Read:
		shared_read(s, e)
	case .Write:
		shared_write(s, e)
	case .Call:
		shared_call(s, e.call)
	case .Return:
		if len(s.walk.stack) > 1 {
			append(&s.exits, leave(f, 0))
		}
	case .Address, .Exit:
	}
}

shared_read :: proc(s: ^Shared_Flow, e: Event) {
	type := type_of(s.c, e.node)
	#partial switch e.use {
	case .Base:
		return
	case .Index:
		if shared_is_fixed_array(type) {
			return
		}
	case .Release:
		if is_pointer(type) {
			if place, ok := shared_pointee(s, e.node); ok {
				shared_access(s, e.node, place, {write = true})
			}
		} else if place, ok := shared_object(s, e.node); ok {
			shared_access(s, e.node, place, {write = true})
		}
		return
	}
	if place, ok := shared_object(s, e.node); ok {
		shared_access(s, e.node, place, {})
	}
}

// "[4]int" and "matrix": an index into one reads the element only.
shared_is_fixed_array :: proc(type: string) -> bool {
	return len(type) > 1 && type[0] == '[' && type[1] != ']' && type[1] != '^' && type[1] != 'd'
}

// Records an access to something the other side may reach. `as` says what kind.
shared_access :: proc(s: ^Shared_Flow, node: ^ast.Expr, place: Place, as: Shared_Access) {
	walk := s.walk
	access := as
	access.global = shared_is_global(s.c, place.entity) && strings.last_index_byte(place.path, '^') <= 0
	open := walk.creator ? shared_open_now(s) : nil
	if walk.creator && len(open) == 0 {
		return
	}
	if !access.global && !shared_is_handed(walk, open, place) || shared_is_safe_type(type_of(s.c, node)) {
		return
	}
	walk.clock += 1
	access.node = node
	access.place = place
	access.at = walk.clock
	access.open = open
	access.locks = shared_locks(s, node.pos.offset)
	access.known = shared_known_at(s, node.pos.offset)
	append(&walk.accesses, access)
}

shared_is_handed :: proc(walk: ^Shared_Walk, open: []Shared_Open, place: Place) -> bool {
	for object in walk.objects {
		if shared_contains(object, place) {
			return true
		}
	}
	for o in open {
		for object in walk.windows[o.window].objects {
			if !o.fresh && shared_overlap(object, place) {
				return true
			}
		}
	}
	return false
}

shared_write :: proc(s: ^Shared_Flow, e: Event) {
	if !e.has_place {
		shared_write_element(s, e)
		return
	}
	place, ok := shared_object(s, e.node)
	if !ok {
		return
	}
	declared := entity(s.c, place.entity).offset == e.node.pos.offset && place.path == ""
	if place.path == "" {
		shared_replace(s, place.entity, declared)
	}
	if !declared {
		shared_access(s, e.node, place, {write = true, adjust = s.walk.file.adjusts[e.node.pos.offset]})
	}
	if e.ranged {
		delete_key(&s.points, place)
		return
	}
	shared_point(s, place, e.node, e.rhs)
	shared_keep_handle(s, place, e.node, e.rhs)
	shared_keep_outcome(s, place, e.rhs)
}

// `m[key] = x` can grow the map, so it writes the map. `threads[i] = thread.create(...)` keeps a handle.
shared_write_element :: proc(s: ^Shared_Flow, e: Event) {
	index, ok := ast.unparen_expr(e.node).derived.(^ast.Index_Expr)
	if !ok {
		return
	}
	base, found := shared_object(s, index.expr)
	if found && strings.has_prefix(type_of(s.c, index.expr), "map[") {
		shared_access(s, index.expr, base, {write = true, adjust = true})
	}
}

// A variable was given a new value: threads handed what it pointed to before keep the old data.
shared_replace :: proc(s: ^Shared_Flow, variable: i32, declared: bool) {
	for window, i in s.walk.windows {
		for object in window.objects {
			if object.entity == variable && (declared || strings.has_prefix(object.path, "^")) {
				shared_mark(s, "object", i, SHARED_CLOSED)
			}
		}
	}
}

// Notes where a pointer now leads, and the pointers in `T{a = &x}`.
shared_point :: proc(s: ^Shared_Flow, place: Place, node, value: ^ast.Expr) {
	if value == nil {
		return
	}
	if lit, ok := ast.unparen_expr(value).derived.(^ast.Comp_Lit); ok {
		for elem in lit.elems {
			field := elem.derived.(^ast.Field_Value) or_continue
			name := field.field.derived.(^ast.Ident) or_continue
			shared_point(s, shared_extend(place, ".", name.name), name, field.value)
		}
		return
	}
	if !is_pointer(type_of(s.c, node)) || text_of(s.c, value) == "nil" {
		return
	}
	target, ok := shared_pointee(s, value)
	old, had := s.points[place]
	if had && (!ok || !old.known || old.place != target) {
		s.points[place] = {}
	} else if ok {
		s.points[place] = {target, true}
	}
	if ok {
		shared_bind_data(s, place, target)
	}
}

// `t.data = &x` between `thread.create` and `thread.start`.
shared_bind_data :: proc(s: ^Shared_Flow, place, target: Place) {
	for window in s.walk.waiting {
		if window.holder != .Named || place != shared_extend(window.handle, ".data") {
			continue
		}
		if param, ok := shared_param(s.c, window.lit, 0); ok {
			append(&window.bindings, Shared_Binding{shared_extend(param, "^.data"), target})
		}
	}
}

shared_keep_handle :: proc(s: ^Shared_Flow, place: Place, node, value: ^ast.Expr) {
	call := shared_call_in(value)
	if call == nil {
		return
	}
	for list in ([2][]^Shared_Window{s.walk.waiting[:], s.walk.windows[:]}) {
		for window in list {
			if window.call == call && window.holder == .Unknown {
				window.holder = .Named
				window.handle = shared_extend(place, "^")
				window.leaf = shared_leaf(s.c, node)
			}
		}
	}
}

shared_keep_outcome :: proc(s: ^Shared_Flow, place: Place, value: ^ast.Expr) {
	call := shared_call_in(value)
	if call == nil || place.path != "" {
		return
	}
	lit := shared_lit_called(s.walk.file, call) or_else nil
	if lit in s.walk.starters {
		s.walk.outcomes[place.entity] = true
	}
}

shared_call_in :: proc(value: ^ast.Expr) -> ^ast.Call_Expr {
	if value == nil {
		return nil
	}
	#partial switch e in ast.unparen_expr(value).derived {
	case ^ast.Call_Expr:
		return e
	case ^ast.Or_Else_Expr:
		return shared_call_in(e.x)
	case ^ast.Or_Return_Expr:
		return shared_call_in(e.expr)
	}
	return nil
}

// --- facts: windows and locks ---

shared_mark :: proc(s: ^Shared_Flow, what: string, window, kind: int) {
	key := Place{s.walk.file.anchor, fmt.aprintf("%s:%d", what, window)}
	s.state.facts[key] = {
		kind = kind,
		at   = window,
	}
}

shared_marked :: proc(s: ^Shared_Flow, what: string, window: int) -> int {
	return s.state.facts[{s.walk.file.anchor, fmt.aprintf("%s:%d", what, window)}].kind
}

shared_open_now :: proc(s: ^Shared_Flow) -> []Shared_Open {
	out: [dynamic]Shared_Open
	for window, i in s.walk.windows {
		if shared_marked(s, "window", i) == SHARED_OPEN {
			fresh := shared_marked(s, "object", i) != SHARED_OPEN
			append(&out, Shared_Open{i, window.since, fresh})
		}
	}
	return out[:]
}

// The locks held at `offset`.
shared_locks :: proc(s: ^Shared_Flow, offset: int) -> []string {
	out: [dynamic]string
	append(&out, ..shared_guarded(s, offset))
	for key in s.state.facts {
		if strings.has_prefix(key.path, "lock:") {
			append(&out, key.path[len("lock:"):])
		}
	}
	return out[:]
}

// Those held by a guard, which is not a fact: it ends with its block.
shared_guarded :: proc(s: ^Shared_Flow, offset: int) -> []string {
	out: [dynamic]string
	append(&out, ..s.locks)
	for guard in s.guards {
		if guard.low <= offset && offset < guard.high {
			append(&out, guard.name)
		}
	}
	return out[:]
}

// --- calls ---

shared_call :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr) {
	callee, known := callee_of(s.c, call)
	if !known {
		if !shared_is_type(s.c, call.expr) && !shared_is_cast(call) {
			shared_unseen(s, call)
		}
		return
	}
	e := entity(s.c, callee.entity)
	lit := shared_lit_called(s.walk.file, call) or_else nil
	switch {
	case shared_is_atomic(callee.name) && (e.kind == .Builtin || callee.pkg == "sync"):
		shared_atomic(s, call, callee.name)
	case e.kind == .Builtin:
	case callee.pkg == "sync" || callee.pkg == "sync_chan":
		shared_sync_call(s, call, callee.name)
	case callee.pkg == "thread":
		if s.walk.creator {
			shared_thread_call(s, call, callee.name)
		}
	case callee.pkg == "runtime":
		shared_runtime_call(s, call)
	case lit != nil:
		shared_follow(s, call, lit)
	case e.kind == .Procedure && shared_is_library(s.c, e.file):
	case:
		shared_unseen(s, call)
	}
}

// `atomic_add` and the like. `atomic_mutex_lock` is a lock, not an access.
shared_is_atomic :: proc(name: string) -> bool {
	for part in ([?]string{"mutex", "sema", "cond"}) {
		if strings.contains(name, part) {
			return false
		}
	}
	return strings.has_prefix(name, "atomic_")
}

// `([]u8)(x)` and the like, which are not calls.
shared_is_cast :: proc(call: ^ast.Call_Expr) -> bool {
	#partial switch _ in ast.unparen_expr(call.expr).derived {
	case ^ast.Selector_Expr, ^ast.Index_Expr, ^ast.Call_Expr, ^ast.Proc_Lit, ^ast.Deref_Expr:
		return false
	}
	return true
}

shared_is_library :: proc(c: ^Check, file: int) -> bool {
	if file < 0 || file >= len(c.sem.files) {
		return false
	}
	path := c.sem.files[file]
	for folder in ([?]string{"/core/", "/base/", "/vendor/"}) {
		if strings.has_prefix(path, strings.concatenate({strings.trim_suffix(ODIN_ROOT, "/"), folder})) {
			return true
		}
	}
	return false
}

// The body of the procedure a call names, when it is in this file.
shared_lit_called :: proc(file: ^Shared_File, call: ^ast.Call_Expr) -> (lit: ^ast.Proc_Lit, ok: bool) {
	callee := callee_of(file.c, call) or_return
	return shared_lit_declared(file, callee.entity)
}

shared_lit_declared :: proc(file: ^Shared_File, index: i32) -> (lit: ^ast.Proc_Lit, ok: bool) {
	e := entity(file.c, index) or_return
	if e.kind != .Procedure || e.file != file.c.exported.file {
		return
	}
	return file.lits[e.offset]
}

// `append(&x, ...)`, `clear(&x)` and the rest of the built-in ones that take what they change by pointer.
shared_runtime_call :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr) {
	if len(call.args) == 0 {
		return
	}
	unary, ok := ast.unparen_expr(call.args[0]).derived.(^ast.Unary_Expr)
	if !ok || unary.op.kind != .And {
		return
	}
	if place, found := shared_object(s, unary.expr); found {
		shared_access(s, unary.expr, place, {write = true, adjust = true})
	}
}

// Code this does not see. It may signal the other side, and may join a thread it can reach.
shared_unseen :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr) {
	shared_note(s.walk, {kind = .Signal, acquire = true, release = true})
	for window, i in s.walk.windows {
		if window.holder == .Nobody {
			continue
		}
		reached := window.holder == .Unknown || shared_is_global(s.c, window.handle.entity)
		for arg in call.args {
			reached ||= shared_mentions(s, arg, window.handle.entity)
		}
		if reached {
			shared_mark(s, "window", i, SHARED_CLOSED)
			window.closed = true
		}
	}
}

shared_mentions :: proc(s: ^Shared_Flow, arg: ^ast.Expr, variable: i32) -> bool {
	#partial switch e in ast.unparen_expr(arg).derived {
	case ^ast.Slice_Expr:
		return shared_mentions(s, e.expr, variable)
	case ^ast.Index_Expr:
		return shared_mentions(s, e.expr, variable)
	case ^ast.Field_Value:
		return shared_mentions(s, e.value, variable)
	}
	object := shared_object(s, arg) or_else {entity = -1}
	pointee := shared_pointee(s, arg) or_else {entity = -1}
	return object.entity == variable || pointee.entity == variable
}

// Runs a procedure of this file in place of the call to it.
shared_follow :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr, lit: ^ast.Proc_Lit) {
	walk := s.walk
	if slice.contains(walk.stack[:], lit) || shared_is_running(s, lit) {
		return // the starter doing a share of the work itself splits it in ways this cannot see
	}
	if len(walk.stack) >= SHARED_DEPTH {
		shared_unseen(s, call)
		return
	}
	inner := shared_flow(walk, lit)
	inner.points = shared_copy_points(s.points)
	inner.locks = shared_guarded(s, call.pos.offset)
	inner.known = shared_known_at(s, call.pos.offset)
	inner.state = clone_state(s.state)
	shared_bind_params(s, &inner, call.args)

	key := shared_visit_key(&inner)
	if exit, again := walk.seen[key]; again {
		shared_repeat(walk, exit)
		s.state = clone_state(exit.state)
		return
	}
	from := walk.clock
	before := len(walk.windows)
	append(&walk.stack, lit)
	exec(&inner, lit.body)
	pop(&walk.stack)
	if len(walk.windows) > before {
		walk.starters[lit] = true
	}
	after := join_all(inner.state, inner.exits[:])
	if after.dead {
		after = clone_state(s.state) // it never returns, or was given up
	}
	walk.seen[key] = {after, from, walk.clock}
	s.state = clone_state(after)
}

shared_is_running :: proc(s: ^Shared_Flow, lit: ^ast.Proc_Lit) -> bool {
	for open in shared_open_now(s) {
		if s.walk.windows[open.window].lit == lit {
			return true
		}
	}
	return false
}

shared_bind_params :: proc(s, inner: ^Shared_Flow, args: []^ast.Expr) {
	count := shared_param_count(inner.lit)
	for i in 0 ..< count {
		param := shared_param(s.c, inner.lit, i) or_continue
		shared_replace(inner, param.entity, true)
		delete_key(&inner.points, param)
		arg := shared_argument(args, i, entity(s.c, param.entity).name)
		for binding in shared_bind(s, param, arg) {
			inner.points[binding.place] = {binding.target, true}
		}
	}
}

// What a parameter gets from an argument: where it points, or where the pointers in a struct point.
shared_bind :: proc(s: ^Shared_Flow, param: Place, arg: ^ast.Expr) -> []Shared_Binding {
	out: [dynamic]Shared_Binding
	if arg == nil {
		return nil
	}
	if is_pointer(entity_type(s.c, param.entity)) {
		if target, ok := shared_pointee(s, arg); ok {
			append(&out, Shared_Binding{param, target})
		}
		return out[:]
	}
	if lit, is_lit := ast.unparen_expr(arg).derived.(^ast.Comp_Lit); is_lit {
		for elem in lit.elems {
			field := elem.derived.(^ast.Field_Value) or_continue
			name := field.field.derived.(^ast.Ident) or_continue
			target := shared_pointee(s, field.value) or_continue
			if is_pointer(type_of(s.c, name)) {
				append(&out, Shared_Binding{shared_extend(param, ".", name.name), target})
			}
		}
		return out[:]
	}
	object, ok := shared_object(s, arg)
	for place, target in s.points {
		if ok && target.known && shared_contains(object, place) && place != object {
			append(&out, Shared_Binding{shared_extend(param, place.path[len(object.path):]), target.place})
		}
	}
	return out[:]
}

shared_argument :: proc(args: []^ast.Expr, index: int, name: string) -> ^ast.Expr {
	for arg, i in args {
		field, named := arg.derived.(^ast.Field_Value)
		if !named {
			if i == index {
				return arg
			}
			continue
		}
		if ident, ok := field.field.derived.(^ast.Ident); ok && ident.name == name {
			return field.value
		}
	}
	return nil
}

shared_param_count :: proc(lit: ^ast.Proc_Lit) -> int {
	count := 0
	if lit.type.params != nil {
		for field in lit.type.params.list {
			count += len(field.names)
		}
	}
	return count
}

shared_param :: proc(c: ^Check, lit: ^ast.Proc_Lit, index: int) -> (param: Place, ok: bool) {
	if lit.type.params == nil {
		return
	}
	left := index
	for field in lit.type.params.list {
		if left >= len(field.names) {
			left -= len(field.names)
			continue
		}
		ident := field.names[left].derived.(^ast.Ident) or_return
		return variable_at(c, ident.pos.offset)
	}
	return
}

// Two visits with the same key do the same things.
shared_visit_key :: proc(s: ^Shared_Flow) -> u64 {
	key := u64(s.lit.pos.offset)
	for fact_place, fact in s.state.facts {
		key += hash.fnv64a(transmute([]u8)fmt.aprintf("%s %d", fact_place.path, fact.kind))
	}
	for place, target in s.points {
		key += hash.fnv64a(transmute([]u8)fmt.aprintf("%v %v", place, target))
	}
	for name in s.locks {
		key += hash.fnv64a(transmute([]u8)fmt.aprintf("held %s", name))
	}
	for k in s.known {
		key += hash.fnv64a(transmute([]u8)fmt.aprintf("known %d %v", k.expr.pos.offset, k.value))
	}
	return key
}

// The accesses of a repeated call are recorded already. Its signals count again, at the time of this call.
shared_repeat :: proc(walk: ^Shared_Walk, exit: Shared_Exit) {
	repeated: [dynamic]Shared_Sync
	for sync, times in walk.syncs {
		for time in times {
			if exit.from < time && time <= exit.to {
				append(&repeated, sync)
				break
			}
		}
	}
	for sync in repeated {
		shared_note(walk, sync)
	}
}

// --- synchronisation ---

shared_note :: proc(walk: ^Shared_Walk, sync: Shared_Sync) {
	walk.clock += 1
	times := walk.syncs[sync]
	append(&times, walk.clock)
	walk.syncs[sync] = times
}

shared_atomic :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr, name: string) {
	if len(call.args) == 0 || strings.has_suffix(name, "_fence") {
		shared_note(s.walk, {kind = .Signal, acquire = true, release = true})
		return
	}
	loads := strings.has_prefix(name, "atomic_load")
	stores := strings.has_prefix(name, "atomic_store")
	target := call.args[0]
	if place, ok := shared_pointee(s, target); ok {
		node := target
		if unary, is_unary := ast.unparen_expr(target).derived.(^ast.Unary_Expr); is_unary {
			node = unary.expr
		}
		shared_access(s, node, place, {write = !loads, atomic = true})
	}
	stored: Shared_Stored
	if stores && len(call.args) > 1 {
		switch text_of(s.c, call.args[1]) {
		case "true":
			stored = .True
		case "false":
			stored = .False
		}
	}
	// A swap can be somebody's lock
	kind: Shared_Sync_Kind = strings.contains(name, "exchange") ? .Signal : .Atomic
	shared_note(s.walk, {shared_name(s, target), kind, !stores, !loads, stored})
}

shared_sync_call :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr, name: string) {
	target := len(call.args) > 0 ? shared_name(s, call.args[0]) : ""
	key := Place{s.walk.file.anchor, strings.concatenate({"lock:", target})}
	switch {
	case strings.contains(name, "unlock"):
		shared_note(s.walk, {name = target, kind = .Mutex, release = true})
		delete_key(&s.state.facts, key)
	case strings.contains(name, "guard"):
		shared_note(s.walk, {name = target, kind = .Mutex, acquire = true, release = true})
		span, ok := s.walk.file.scopes[call.pos.offset]
		if !ok {
			span = {call.end.offset, s.lit.end.offset}
		}
		append(&s.guards, Shared_Guard{span, target})
	case strings.contains(name, "lock"):
		shared_note(s.walk, {name = target, kind = .Mutex, acquire = true})
		s.state.facts[key] = {
			kind = 1,
		}
	case:
		shared_note(s.walk, {name = target, kind = .Signal, acquire = true, release = true})
	}
}

// --- threads ---

shared_thread_call :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr, name: string) {
	switch {
	case name == "create":
		if window := shared_window(s, call); window != nil {
			append(&s.walk.waiting, window)
		}
	case strings.has_prefix(name, "create_and_start"):
		shared_open(s, shared_window(s, call))
	case strings.has_prefix(name, "run"):
		if window := shared_window(s, call); window != nil {
			window.holder = .Nobody
			shared_open(s, window)
		}
	case name == "start" || name == "pool_start":
		shared_start_waiting(s, call)
	case name == "pool_init":
		if pool, ok := shared_first_pointee(s, call); ok {
			s.walk.idle[pool] = true
		}
	case name == "pool_add_task":
		shared_add_task(s, call)
	case name == "yield" || strings.has_prefix(name, "current"):
	case:
		shared_close(s, call) // join, destroy, is_done, pool_finish and the calls that ask a pool how far it is
	}
}

shared_first_pointee :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr) -> (place: Place, ok: bool) {
	if len(call.args) == 0 {
		return
	}
	return shared_pointee(s, call.args[0])
}

// The start a call describes: the procedure among its arguments, and the data before it. nil when it is elsewhere.
shared_window :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr) -> ^Shared_Window {
	for arg, i in call.args {
		lit := shared_lit_of(s.walk.file, arg) or_continue
		window := new(Shared_Window)
		window.call = call
		window.lit = lit
		window.leaf = -1
		window.known = shared_known_at(s, call.pos.offset)
		if len(call.args) > 0 && i > 0 && !shared_is_pool(s.c, call.args[0]) {
			for given, j in call.args[:i] {
				param := shared_param(s.c, lit, j) or_continue
				append(&window.bindings, ..shared_bind(s, param, given))
			}
		}
		return window
	}
	return nil
}

shared_is_pool :: proc(c: ^Check, expr: ^ast.Expr) -> bool {
	return shared_base_type(type_of(c, expr)) == "Pool"
}

shared_lit_of :: proc(file: ^Shared_File, arg: ^ast.Expr) -> (lit: ^ast.Proc_Lit, ok: bool) {
	#partial switch e in ast.unparen_expr(arg).derived {
	case ^ast.Proc_Lit:
		return e, e.body != nil
	case ^ast.Field_Value:
		return shared_lit_of(file, e.value)
	case ^ast.Ident:
		return shared_lit_declared(file, entity_at(file.c, e.pos.offset))
	}
	return
}

shared_add_task :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr) {
	window := shared_window(s, call)
	pool, ok := shared_first_pointee(s, call)
	if window == nil {
		return
	}
	if ok {
		window.holder = .Named
		window.handle = pool
	}
	param, has_param := shared_param(s.c, window.lit, 0)
	data := shared_argument(call.args, 3, "data")
	if target, found := shared_pointee(s, data); found && has_param {
		append(&window.bindings, Shared_Binding{shared_extend(param, ".data"), target})
	}
	if ok && s.walk.idle[pool] {
		append(&s.walk.waiting, window)
	} else {
		shared_open(s, window)
	}
}

shared_start_waiting :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr) {
	handle, ok := shared_first_pointee(s, call)
	delete_key(&s.walk.idle, handle)
	still_waiting: [dynamic]^Shared_Window
	for window in s.walk.waiting {
		if ok ? window.holder == .Named && window.handle == handle : window.holder == .Unknown {
			shared_open(s, window)
		} else {
			append(&still_waiting, window)
		}
	}
	s.walk.waiting = still_waiting
}

shared_open :: proc(s: ^Shared_Flow, started: ^Shared_Window) {
	if started == nil {
		return
	}
	walk := s.walk
	for binding in started.bindings {
		shared_add_object(&started.objects, binding.target)
	}
	shared_add_stored(s, &started.objects)
	beside := shared_open_now(s)
	index := -1
	for window, i in walk.windows {
		if window.call == started.call && slice.equal(window.objects[:], started.objects[:]) {
			index = i
		}
	}
	if index < 0 {
		index = len(walk.windows)
		append(&walk.windows, started)
		append(&walk.file.started, started)
		started.thread = shared_walk_thread(s, started)
	}
	window := walk.windows[index]
	for open in beside {
		if walk.windows[open.window].lit != window.lit {
			append(&window.beside, open)
			continue
		}
		window.again = true
		window.again_same ||= !open.fresh && shared_same_objects(walk.windows[open.window], window)
	}
	walk.clock += 1
	window.since = walk.clock
	shared_mark(s, "window", index, SHARED_OPEN)
	shared_mark(s, "object", index, SHARED_OPEN)
}

shared_same_objects :: proc(a, b: ^Shared_Window) -> bool {
	return len(a.objects) > 0 && slice.equal(a.objects[:], b.objects[:])
}

shared_add_object :: proc(objects: ^[dynamic]Place, place: Place) {
	if !slice.contains(objects[:], place) {
		append(objects, place)
	}
}

// Pointers the starter stored in what it hands over lead the thread further.
shared_add_stored :: proc(s: ^Shared_Flow, objects: ^[dynamic]Place) {
	for i := 0; i < len(objects); i += 1 { // the list grows by at most one entry for each known pointer
		object := objects[i]
		for place, target in s.points {
			if target.known && shared_contains(object, place) {
				shared_add_object(objects, target.place)
			}
		}
	}
}

// Ends the windows of the threads a call joins, or of all when it cannot tell which.
shared_close :: proc(s: ^Shared_Flow, call: ^ast.Call_Expr) {
	matched := false
	for arg in call.args {
		handle := shared_pointee(s, arg) or_continue
		if len(s.walk.windows) == 0 {
			append(&s.walk.ends, Shared_End{handle, shared_leaf(s.c, arg)})
		}
		for window, i in s.walk.windows {
			if window.holder == .Named && window.handle == handle {
				matched = true
				window.closed = true
				shared_mark(s, "window", i, SHARED_CLOSED)
			}
		}
	}
	if matched {
		return
	}
	for window, i in s.walk.windows {
		if window.holder != .Nobody {
			window.closed = true
			shared_mark(s, "window", i, SHARED_CLOSED)
		}
	}
}

// --- judging ---

// The worst pair found for one piece of data.
Shared_Clash :: struct {
	data:   int,
	rank:   int,
	mine:   Shared_Access, // reported
	other:  Shared_Access,
	inside: bool, // `mine` is in the thread procedure
}

shared_judge :: proc(walk: ^Shared_Walk) {
	if walk.events > SHARED_EVENTS {
		return
	}
	for window, i in walk.windows {
		if window.thread.events > SHARED_EVENTS {
			continue
		}
		shared_judge_starter(walk, window, i)
		if window.again {
			shared_judge_twins(walk, window)
		}
		for open in window.beside {
			other := walk.windows[open.window]
			if other.thread.events <= SHARED_EVENTS {
				shared_judge_pair(walk.file, other, window, open.fresh)
			}
		}
	}
}

shared_judge_starter :: proc(walk: ^Shared_Walk, window: ^Shared_Window, index: int) {
	clashes: [dynamic]Shared_Clash
	for a in walk.accesses {
		open := shared_find_open(a.open, index) or_continue
		if open.fresh && !a.global || shared_failed(walk, a.known) {
			continue
		}
		if shared_unrelated(window.known, a.known) || window.closed && shared_has_other(window.known, a.known) {
			continue
		}
		for b in window.thread.accesses {
			if shared_clash(walk, a, window.thread, b, open.since) {
				shared_keep_worst(walk.file.c, &clashes, a, b)
			}
		}
	}
	for clash in clashes {
		shared_report(walk.file, clash, window, "other code")
	}
}

shared_find_open :: proc(open: []Shared_Open, window: int) -> (found: Shared_Open, ok: bool) {
	for o in open {
		if o.window == window {
			return o, true
		}
	}
	return
}

// Two different thread procedures running at once.
shared_judge_pair :: proc(file: ^Shared_File, first, second: ^Shared_Window, fresh: bool) {
	clashes: [dynamic]Shared_Clash
	for a in first.thread.accesses {
		if fresh && !a.global {
			continue
		}
		for b in second.thread.accesses {
			if shared_clash(first.thread, a, second.thread, b, -1) {
				shared_keep_worst(file.c, &clashes, a, b)
			}
		}
	}
	for clash in clashes {
		shared_report(file, clash, second, shared_describe(file, first))
	}
}

// Several threads running the same procedure.
shared_judge_twins :: proc(walk: ^Shared_Walk, window: ^Shared_Window) {
	file := walk.file
	for a in window.thread.accesses {
		if !a.write || !a.adjust || !shared_is_bare(a) || !(a.global || window.again_same) {
			continue
		}
		if shared_picks_one(file.c, a.known) || shared_waited(window.thread, a.at) || shared_is_new(file, a, window) {
			continue
		}
		report(
			file.c,
			a.node.pos,
			"`%s` is changed here by every thread running %s, and line %d starts several: hold a mutex, " +
			"or use sync.atomic_add",
			text_of(file.c, a.node),
			shared_title(file, window.lit),
			line_of(file.c, window.call.pos.offset),
		)
	}
}

// False when this data was reported for this thread procedure before.
shared_is_new :: proc(file: ^Shared_File, a: Shared_Access, window: ^Shared_Window) -> (known: bool) {
	key := [2]int{int(shared_leaf(file.c, a.node)), window.lit.pos.offset}
	known = file.reported[key]
	file.reported[key] = true
	return
}

shared_is_bare :: proc(a: Shared_Access) -> bool {
	return !a.atomic && len(a.locks) == 0
}

// True when a condition can let one thread of many through: it asks for a local value, or for something atomic.
shared_picks_one :: proc(c: ^Check, known: []Shared_Known) -> bool {
	Search :: struct {
		c:     ^Check,
		found: bool,
	}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		search := (^Search)(v.data)
		#partial switch n in node.derived {
		case ^ast.Call_Expr:
			search.found = true
		case ^ast.Ident:
			e, ok := entity(search.c, entity_at(search.c, n.pos.offset))
			is_variable := ok && (e.kind == .Variable || e.kind == .Parameter)
			is_local := is_variable && (e.pkg == "" || shared_is_inside(search.c, e))
			is_index := ok && e.name == "user_index"
			search.found ||= is_index || is_local && !is_pointer(type_of(search.c, n))
		}
		return v
	}
	search := Search {
		c = c,
	}
	v := ast.Visitor{visit, &search}
	for k in known {
		if k.clause {
			return true
		}
		if !k.loop {
			ast.walk(&v, k.expr)
		}
	}
	return search.found
}

shared_waited :: proc(walk: ^Shared_Walk, at: int) -> bool {
	for sync, times in walk.syncs {
		if sync.kind == .Signal && sync.acquire && times[0] < at {
			return true
		}
	}
	return false
}

// True when nothing keeps `a` and `b`, on different threads, from meeting.
shared_clash :: proc(
	first: ^Shared_Walk,
	a: Shared_Access,
	second: ^Shared_Walk,
	b: Shared_Access,
	since: int,
) -> bool {
	if !(a.write || b.write) || !(shared_is_bare(a) || shared_is_bare(b)) || !shared_overlap(a.place, b.place) {
		return false
	}
	return !shared_ordered(first, a, second, b, -1) && !shared_ordered(second, b, first, a, since)
}

// True when the side of `a` signals after it something the side of `b` waits for before it, later than `since`.
shared_ordered :: proc(
	first: ^Shared_Walk,
	a: Shared_Access,
	second: ^Shared_Walk,
	b: Shared_Access,
	since: int,
) -> bool {
	for wait, times in second.syncs {
		if !wait.acquire || !shared_any_between(times[:], since, b.at) {
			continue
		}
		for name in a.locks {
			if shared_pairs(first, a, second, b, {name = name, kind = .Mutex, release = true}, wait) {
				return true
			}
		}
		for signal, signal_times in first.syncs {
			follows := signal.release && signal_times[len(signal_times) - 1] > a.at
			if follows && shared_pairs(first, a, second, b, signal, wait) {
				return true
			}
		}
	}
	return false
}

shared_any_between :: proc(times: []int, low, high: int) -> bool {
	for time in times {
		if low < time && time < high {
			return true
		}
	}
	return false
}

shared_pairs :: proc(
	first: ^Shared_Walk,
	a: Shared_Access,
	second: ^Shared_Walk,
	b: Shared_Access,
	signal, wait: Shared_Sync,
) -> bool {
	if signal.name == "" || wait.name == "" {
		return true
	}
	if signal.name != wait.name || signal.name == shared_place_name(first.file.c, a.place) {
		return false
	}
	if signal.kind == .Mutex && wait.kind == .Mutex {
		return shared_carries(first, second, signal.name, a.place)
	}
	// `for !atomic_load(&stop) {here}` runs before `atomic_store(&stop, true)`, not after it
	for k in b.known {
		if k.flag == wait.name && signal.stored != .Unknown && k.value != (signal.stored == .True) {
			return false
		}
	}
	return true
}

// A mutex orders two accesses outside it only by way of something else written and read while it is held.
shared_carries :: proc(first, second: ^Shared_Walk, lock: string, apart: Place) -> bool {
	for a in first.accesses {
		if !a.write || !slice.contains(a.locks, lock) || shared_overlap(a.place, apart) {
			continue
		}
		for b in second.accesses {
			if slice.contains(b.locks, lock) && shared_overlap(a.place, b.place) {
				return true
			}
		}
	}
	return false
}

// --- reporting ---

// `a` is the starter's side. An unprotected write is worth more than an unprotected read, the starter's more than the thread's.
shared_keep_worst :: proc(c: ^Check, clashes: ^[dynamic]Shared_Clash, a, b: Shared_Access) {
	clash := Shared_Clash {
		data  = int(shared_leaf(c, a.write ? a.node : b.node)),
		mine  = a,
		other = b,
		rank  = shared_rank(a) * 2 + 1,
	}
	if rank := shared_rank(b) * 2; rank > clash.rank {
		clash.mine, clash.other = b, a
		clash.rank = rank
		clash.inside = true
	}
	for &kept in clashes {
		if kept.data == clash.data {
			if clash.rank > kept.rank {
				kept = clash
			}
			return
		}
	}
	append(clashes, clash)
}

shared_rank :: proc(a: Shared_Access) -> int {
	if !shared_is_bare(a) {
		return -1
	}
	return a.write ? 2 : 1
}

shared_report :: proc(file: ^Shared_File, clash: Shared_Clash, window: ^Shared_Window, opposite: string) {
	key := [2]int{clash.data, window.lit.pos.offset}
	if file.reported[key] {
		return
	}
	file.reported[key] = true
	c := file.c
	thread := shared_describe(file, window)
	spot, who := "", thread
	if clash.inside {
		spot, who = strings.concatenate({" in ", thread}), opposite
	} else if opposite != "other code" {
		spot = strings.concatenate({" in ", opposite})
	}
	report(
		c,
		clash.mine.node.pos,
		"`%s` is %s here%s while %s %s it%s on line %d: hold one mutex on both sides, use sync.atomic_* on both, " +
		"or join the thread first",
		text_of(c, clash.mine.node),
		clash.mine.write ? "written" : "read",
		spot,
		who,
		clash.other.write ? "writes" : "reads",
		clash.other.atomic ? " atomically" : len(clash.other.locks) > 0 ? " under a lock" : "",
		line_of(c, clash.other.node.pos.offset),
	)
}

shared_describe :: proc(file: ^Shared_File, window: ^Shared_Window) -> string {
	line := line_of(file.c, window.call.pos.offset)
	return fmt.aprintf("%s (started on line %d)", shared_title(file, window.lit), line)
}

shared_title :: proc(file: ^Shared_File, lit: ^ast.Proc_Lit) -> string {
	if name := file.names[lit]; name != "" {
		return fmt.aprintf("thread procedure `%s`", name)
	}
	return "the thread procedure"
}

// --- joined elsewhere ---

// A procedure that joins a thread started elsewhere in the file runs beside it until the join.
shared_judge_stop :: proc(file: ^Shared_File, walk: ^Shared_Walk) {
	for end in walk.ends {
		started := shared_only_start(file, end.leaf)
		if started == nil || started.lit == walk.stack[0] {
			continue
		}
		window := new(Shared_Window)
		window.call = started.call
		window.lit = started.lit
		window.holder = .Named
		window.handle = end.handle
		window.leaf = end.leaf
		for binding in started.bindings {
			target := shared_translate(file.c, binding.target, started.handle, end.handle) or_continue
			append(&window.bindings, Shared_Binding{binding.place, target})
		}
		shared_judge(shared_walk_root(file, walk.stack[0], window))
	}
}

// The one start whose handle is kept in this variable or field. nil when there are none or several.
shared_only_start :: proc(file: ^Shared_File, leaf: i32) -> ^Shared_Window {
	only: ^Shared_Window
	for window in file.started {
		if leaf < 0 || window.leaf != leaf {
			continue
		}
		if only != nil && only.call != window.call {
			return nil
		}
		only = window
	}
	return only
}

// `p^` in the procedure that keeps the handle in `p^.thread` is `q^` where it is joined as `q^.thread`.
shared_translate :: proc(c: ^Check, target, handle, joined: Place) -> (place: Place, ok: bool) {
	if shared_is_global(c, target.entity) {
		return target, true
	}
	if target.entity != handle.entity || !strings.has_prefix(handle.path, target.path) {
		return
	}
	rest := handle.path[len(target.path):]
	if !strings.has_suffix(joined.path, rest) {
		return
	}
	return {joined.entity, joined.path[:len(joined.path) - len(rest)]}, true
}
