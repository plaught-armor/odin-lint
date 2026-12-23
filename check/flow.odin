/*
The flow engine: runs one procedure's statements in the order they execute and tells a rule what happens.

A rule keeps facts about places ("p was freed on line 9"). Where paths meet, facts from both are kept, so a fact
means "on some path". Loops run twice, which carries a fact from the end of the body back to its start. Deferred
statements run where the program would run them: at the end of their block, and at each return, break, continue and
or_return that leaves it.

Not seen: what a called procedure does, and anything reached through an index. A call that could have changed a place
ends the facts about it, so what a rule does not know stays silent.
*/
package odin_lint

import "core:odin/ast"
import "core:strings"

// A variable, or a field reached from one by name: `p` is {p, ""}, `s.buf` is {s, ".buf"}, `p^` is {p, "^"}.
Place :: struct {
	entity: i32,
	path:   string,
}

Fact :: struct {
	kind:  int, // the rule's own meaning. Where two paths disagree the higher kind wins
	at:    int, // offset of the cause, for the message
	other: Place, // a second place this one depends on, if the rule needs it
	maybe: bool, // holds on some paths only
}

State :: struct {
	facts: map[Place]Fact,
	dead:  bool, // no path gets here
}

Use :: enum {
	Value, // its value is read
	Arg, // passed to a call
	Release, // given to the built-in `free` or `delete`
	Return, // returned
	Compare, // an operand of == or !=
	Deref, // followed as a pointer
	Index, // indexed, sliced or iterated
	Base, // a struct value one of whose fields is reached. The struct itself is not read
	Discard, // evaluated as a statement
}

Event_Kind :: enum {
	Read,
	Address, // `&place`, or `&expr` when there is no place
	Write, // assigned or declared
	Call, // after its arguments were evaluated
	Return, // after its results were evaluated, before deferred statements run
	Exit, // the procedure is left by `return` or `or_return`, after deferred statements ran
}

Event :: struct {
	kind:      Event_Kind,
	node:      ^ast.Expr, // the expression, to report at. nil for Return
	place:     Place,
	has_place: bool, // false for a target or operand like `a[i]`
	use:       Use, // Read, Call: what happens to the value
	rhs:       ^ast.Expr, // Write: the value, nil when zeroed
	result:    int, // Write: which result of `rhs`, when one call fills several targets
	several:   bool, // Write: `rhs` fills several targets
	rhs_fact:  Fact, // Write: the fact the value's place had
	has_fact:  bool, // Write: whether it had one
	ranged:    bool, // Write: a loop variable over `rhs`
	by_ref:    bool, // Write: a loop variable declared as `&x`
	call:      ^ast.Call_Expr, // Call
	results:   []^ast.Expr, // Return
	at:        int, // Exit: offset of what leaves
	old_fact:  Fact, // Write: the fact the target had before
	had_old:   bool, // Write: whether it had one
}

Flow :: struct {
	c:         ^Check,
	on_event:  proc(f: ^Flow, e: Event),
	lit:       ^ast.Proc_Lit,
	state:     State,
	defers:    [dynamic]^ast.Stmt,
	frames:    [dynamic]Frame,
	returning: []^ast.Expr, // while deferred statements run because of a return: what it returns
	own_calls: bool, // the rule decides what a call does to its facts
	user:      rawptr, // the rule's own data
	settled:   map[Place]bool, // while they run: named results known to be zero (false) or not (true)
}

Frame_Kind :: enum {
	Block,
	Switch,
	Loop,
}

// Something `break` or `continue` can leave.
Frame :: struct {
	kind:      Frame_Kind,
	label:     string,
	defers:    int, // how many were pending on entry
	breaks:    [dynamic]State,
	continues: [dynamic]State,
}

// Runs every procedure in the file through `on_event`, each starting with no facts.
run_flow :: proc(c: ^Check, on_event: proc(f: ^Flow, e: Event)) {
	for p in c.procs {
		if is_inactive(c, p.lit) {
			continue
		}
		f := Flow {
			c        = c,
			on_event = on_event,
			lit      = p.lit,
		}
		exec(&f, p.lit.body)
	}
}

// --- places and facts ---

place_of :: proc(c: ^Check, expr: ^ast.Expr) -> (place: Place, ok: bool) {
	if expr == nil {
		return
	}
	#partial switch e in expr.derived {
	case ^ast.Paren_Expr:
		return place_of(c, e.expr)
	case ^ast.Ident:
		return variable_at(c, e.pos.offset)
	case ^ast.Selector_Expr:
		if is_package(c, e.expr) {
			return variable_at(c, e.field.pos.offset)
		}
		base := place_of(c, e.expr) or_return
		return {base.entity, strings.concatenate({base.path, ".", e.field.name})}, true
	case ^ast.Deref_Expr:
		base := place_of(c, e.expr) or_return
		return {base.entity, strings.concatenate({base.path, "^"})}, true
	}
	return
}

variable_at :: proc(c: ^Check, offset: int) -> (place: Place, ok: bool) {
	index := entity_at(c, offset)
	e := entity(c, index) or_return
	return {index, ""}, e.kind == .Variable || e.kind == .Parameter
}

is_package :: proc(c: ^Check, expr: ^ast.Expr) -> bool {
	ident := expr.derived.(^ast.Ident) or_return
	e := entity(c, entity_at(c, ident.pos.offset)) or_return
	return e.kind == .Import
}

// True for the place itself and everything reached through it. An `outer` path that ends in "." stands for the fields.
is_within :: proc(inner, outer: Place) -> bool {
	if inner.entity != outer.entity || !strings.has_prefix(inner.path, outer.path) {
		return false
	}
	rest := inner.path[len(outer.path):]
	return rest == "" || strings.has_suffix(outer.path, ".") || strings.index_byte(".^#", rest[0]) >= 0
}

forget :: proc(state: ^State, place: Place) {
	gone: [dynamic]Place
	for key in state.facts {
		if is_within(key, place) {
			append(&gone, key)
		}
	}
	for key in gone {
		delete_key(&state.facts, key)
	}
}

clone_state :: proc(s: State) -> State {
	out := State {
		dead = s.dead,
	}
	for key, fact in s.facts {
		out.facts[key] = fact
	}
	return out
}

// Where two paths meet. A fact held on one of them only is kept, marked `maybe`.
join :: proc(a, b: State) -> State {
	if a.dead {
		return clone_state(b)
	}
	out := clone_state(a)
	if b.dead {
		return out
	}
	for _, &fact in out.facts {
		fact.maybe = true
	}
	for key, fact in b.facts {
		mine, both := a.facts[key]
		merged := fact
		merged.maybe = true
		if both {
			merged = mine.kind >= fact.kind ? mine : fact
			merged.maybe = mine.maybe || fact.maybe || mine.kind != fact.kind
		}
		out.facts[key] = merged
	}
	return out
}

emit :: proc(f: ^Flow, e: Event) {
	if !f.state.dead {
		f.on_event(f, e)
	}
}

// --- expressions, in evaluation order ---

eval :: proc(f: ^Flow, expr: ^ast.Expr, use := Use.Value) {
	if expr == nil || f.state.dead {
		return
	}
	#partial switch e in expr.derived {
	case ^ast.Ident:
		read(f, expr, use)
	case ^ast.Paren_Expr:
		eval(f, e.expr, use)
	case ^ast.Selector_Expr:
		eval_base(f, e.expr)
		read(f, expr, use)
	case ^ast.Deref_Expr:
		eval(f, e.expr, .Deref)
		read(f, expr, use)
	case ^ast.Index_Expr:
		eval(f, e.expr, .Index)
		eval(f, e.index)
	case ^ast.Matrix_Index_Expr:
		eval(f, e.expr, .Index)
		eval(f, e.row_index)
		eval(f, e.column_index)
	case ^ast.Slice_Expr:
		eval(f, e.expr, .Index)
		eval(f, e.low)
		eval(f, e.high)
	case ^ast.Unary_Expr:
		if e.op.kind == .And {
			eval_target(f, e.expr)
			place, ok := place_of(f.c, e.expr)
			emit(f, {kind = .Address, node = expr, place = place, has_place = ok})
		} else {
			eval(f, e.expr)
		}
	case ^ast.Binary_Expr:
		#partial switch e.op.kind {
		case .Cmp_And, .Cmp_Or:
			eval(f, e.left)
			eval_maybe(f, e.right)
		case .Cmp_Eq, .Not_Eq:
			eval(f, e.left, .Compare)
			eval(f, e.right, .Compare)
		case:
			eval(f, e.left)
			eval(f, e.right)
		}
	case ^ast.Ternary_If_Expr:
		eval(f, e.cond)
		eval_either(f, e.x, e.y, use)
	case ^ast.Ternary_When_Expr:
		eval_either(f, e.x, e.y, use)
	case ^ast.Or_Else_Expr:
		eval(f, e.x, use)
		eval_maybe(f, e.y)
	case ^ast.Or_Return_Expr:
		eval(f, e.expr, use)
		settle_failure(f)
		// That path ends here. Only what its deferred statements and the exit reported matters.
		left := leave(f, 0) // before `staying` is taken: it runs the deferred statements on the current map
		staying := f.state
		f.state = left
		emit(f, {kind = .Exit, at = e.pos.offset})
		f.state = staying
		f.settled = nil
	case ^ast.Or_Branch_Expr:
		eval(f, e.expr, use)
		branch(f, e.token.kind == .Or_Break, label_text(e.label))
	case ^ast.Type_Assertion:
		eval(f, e.expr, use)
	case ^ast.Type_Cast:
		eval(f, e.expr, use)
	case ^ast.Auto_Cast:
		eval(f, e.expr, use)
	case ^ast.Tag_Expr:
		eval(f, e.expr, use)
	case ^ast.Ellipsis:
		eval(f, e.expr, use)
	case ^ast.Field_Value:
		eval(f, e.value, use)
	case ^ast.Comp_Lit:
		for elem in e.elems {
			eval(f, elem)
		}
	case ^ast.Selector_Call_Expr:
		eval(f, e.call, use)
	case ^ast.Call_Expr:
		eval_call(f, e, use)
	}
	// Literals and types read nothing. A procedure literal is run on its own.
}

eval_call :: proc(f: ^Flow, e: ^ast.Call_Expr, use: Use) {
	callee, known := callee_of(f.c, e)
	if !known {
		eval(f, e.expr)
	} else if selector, ok := ast.unparen_expr(e.expr).derived.(^ast.Selector_Expr); ok {
		eval_base(f, selector.expr) // `s.callback(x)` and `s->method(x)` read `s`
	}
	target := released(f.c, e) or_else nil
	for arg in e.args {
		eval(f, arg, arg == target ? .Release : .Arg)
	}
	emit(f, {kind = .Call, node = e, call = e, use = use})
	if !f.own_calls && (!known || callee.pkg != "runtime") {
		forget_reachable(f, e)
	}
	if known && never_returns(f.c, callee) {
		f.state.dead = true
	}
}

// The exported types leave out `-> !`, so this knows the core procedures by name and reads the declarations of
// this file. One declared `-> !` in another file of the project is not seen.
never_returns :: proc(c: ^Check, callee: Callee) -> bool {
	switch callee.called {
	case "panic", "panic_contextless", "unimplemented", "unreachable", "trap":
		return callee.pkg == "runtime" || callee.pkg == "intrinsics" || entity(c, callee.entity).kind == .Builtin
	case "exit", "abort":
		return callee.pkg == "os"
	case "panicf":
		return callee.pkg == "fmt" || callee.pkg == "log"
	}
	if callee.pkg != c.file.pkg_name {
		return false
	}
	for p in c.procs {
		if p.lit.type.diverging && p.name == callee.called {
			return true
		}
	}
	return false
}

// What a call to the built-in `free` or `delete` releases.
released :: proc(c: ^Check, call: ^ast.Call_Expr) -> (target: ^ast.Expr, ok: bool) {
	callee := callee_of(c, call) or_return
	if callee.pkg != "runtime" || len(call.args) == 0 {
		return
	}
	switch callee.called {
	case "free", "delete":
		return call.args[0], true
	}
	return
}

// Ends the facts about everything the called procedure could have written: globals, `&x`, and what pointers reach.
forget_reachable :: proc(f: ^Flow, call: ^ast.Call_Expr) {
	gone: [dynamic]Place
	for key in f.state.facts {
		if entity(f.c, key.entity).pkg != "" {
			append(&gone, key)
		}
	}
	for key in gone {
		delete_key(&f.state.facts, key)
	}
	for arg in call.args {
		forget_through(f, arg)
	}
	if selector, ok := ast.unparen_expr(call.expr).derived.(^ast.Selector_Expr); ok {
		forget_through(f, selector.expr) // `s->method()` passes s
	}
}

forget_through :: proc(f: ^Flow, passed: ^ast.Expr) {
	expr := ast.unparen_expr(passed)
	if field, ok := expr.derived.(^ast.Field_Value); ok {
		expr = field.value
	}
	if unary, ok := expr.derived.(^ast.Unary_Expr); ok && unary.op.kind == .And {
		if place, found := place_of(f.c, unary.expr); found {
			forget(&f.state, place)
		}
		return
	}
	place, ok := place_of(f.c, expr)
	if ok && is_pointer(type_of(f.c, expr)) {
		forget(&f.state, {place.entity, strings.concatenate({place.path, "."})})
		forget(&f.state, {place.entity, strings.concatenate({place.path, "^"})})
	}
}

read :: proc(f: ^Flow, expr: ^ast.Expr, use: Use) {
	if place, ok := place_of(f.c, expr); ok {
		emit(f, {kind = .Read, node = expr, place = place, has_place = true, use = use})
	}
}

// The part before the dot. A pointer there is followed, a struct value is not read as a whole.
eval_base :: proc(f: ^Flow, expr: ^ast.Expr) {
	if is_package(f.c, expr) {
		return
	}
	eval(f, expr, is_pointer(type_of(f.c, expr)) ? .Deref : .Base)
}

// The left side of an assignment, or the operand of `&`: everything read to find it, but not the target itself.
eval_target :: proc(f: ^Flow, expr: ^ast.Expr) {
	if expr == nil {
		return
	}
	#partial switch e in expr.derived {
	case ^ast.Ident:
	case ^ast.Paren_Expr:
		eval_target(f, e.expr)
	case ^ast.Selector_Expr:
		eval_base(f, e.expr)
	case ^ast.Deref_Expr:
		eval(f, e.expr, .Deref)
	case:
		eval(f, expr)
	}
}

// Evaluates something that only some paths reach.
eval_maybe :: proc(f: ^Flow, expr: ^ast.Expr) {
	before := clone_state(f.state)
	eval(f, expr)
	f.state = join(f.state, before)
}

eval_either :: proc(f: ^Flow, x, y: ^ast.Expr, use: Use) {
	before := clone_state(f.state)
	eval(f, x, use)
	after_x := f.state
	f.state = before
	eval(f, y, use)
	f.state = join(after_x, f.state)
}

// --- leaving blocks ---

// The state after running what is deferred above `base`, on a copy. The path that stays is untouched.
leave :: proc(f: ^Flow, base: int) -> State {
	staying := clone_state(f.state)
	run_defers(f, base)
	left := f.state
	f.state = staying
	return left
}

// Runs the statements deferred above `base`, last first. They stay pending for other paths.
run_defers :: proc(f: ^Flow, base: int) {
	pending := f.defers
	defer f.defers = pending
	for i := len(pending) - 1; i >= base; i -= 1 {
		f.defers = {}
		exec(f, pending[i])
	}
}

// --- results a deferred statement tests ---

// `return p, nil` sets the named result `err` to nil before `defer if err != nil {...}` runs.
settle_results :: proc(f: ^Flow, results: []^ast.Expr) {
	names := result_names(f)
	if len(names) != len(results) {
		return
	}
	for name, i in names {
		place := place_of(f.c, name) or_continue
		if nonzero, known := is_nonzero(results[i]); known {
			f.settled[place] = nonzero
		}
	}
}

// `or_return` leaves with the last result set to what failed: false, or an error that is not nil.
settle_failure :: proc(f: ^Flow) {
	names := result_names(f)
	if len(names) == 0 {
		return
	}
	last := names[len(names) - 1]
	if place, ok := place_of(f.c, last); ok {
		f.settled[place] = type_of(f.c, last) != "bool"
	}
}

result_names :: proc(f: ^Flow) -> []^ast.Expr {
	names: [dynamic]^ast.Expr
	if f.lit.type.results != nil {
		for field in f.lit.type.results.list {
			append(&names, ..field.names)
		}
	}
	return names[:]
}

is_nonzero :: proc(expr: ^ast.Expr) -> (nonzero, known: bool) {
	#partial switch e in expr.derived {
	case ^ast.Paren_Expr:
		return is_nonzero(e.expr)
	case ^ast.Ident:
		return e.name == "true", e.name == "nil" || e.name == "false" || e.name == "true"
	case ^ast.Implicit_Selector_Expr:
		return false, e.field.name == "None"
	case ^ast.Comp_Lit:
		return false, e.type == nil && len(e.elems) == 0
	}
	return
}

// What a condition comes to, when named results settle it.
settled_truth :: proc(f: ^Flow, cond: ^ast.Expr) -> (holds, known: bool) {
	if cond == nil || len(f.settled) == 0 {
		return
	}
	#partial switch e in cond.derived {
	case ^ast.Paren_Expr:
		return settled_truth(f, e.expr)
	case ^ast.Ident:
		place := place_of(f.c, e) or_return
		return f.settled[place]
	case ^ast.Unary_Expr:
		if e.op.kind == .Not {
			holds = settled_truth(f, e.expr) or_return
			return !holds, true
		}
	case ^ast.Binary_Expr:
		#partial switch e.op.kind {
		case .Cmp_And, .Cmp_Or:
			decides := e.op.kind == .Cmp_Or // `true ||` and `false &&` settle it alone
			left, left_known := settled_truth(f, e.left)
			right, right_known := settled_truth(f, e.right)
			if (left_known && left == decides) || (right_known && right == decides) {
				return decides, true
			}
			return !decides, left_known && right_known
		case .Cmp_Eq, .Not_Eq:
			value, other := e.left, e.right
			if _, ok := is_nonzero(value); ok {
				value, other = other, value
			}
			other_nonzero := is_nonzero(other) or_return
			place := place_of(f.c, value) or_return
			nonzero := f.settled[place] or_return
			if nonzero && other_nonzero && type_of(f.c, value) != "bool" {
				return // two values that are not zero can still differ
			}
			return (nonzero == other_nonzero) == (e.op.kind == .Cmp_Eq), true
		}
	}
	return
}

branch :: proc(f: ^Flow, is_break: bool, label: string) {
	for i := len(f.frames) - 1; i >= 0; i -= 1 {
		kind := f.frames[i].kind
		matches := label != "" ? f.frames[i].label == label : kind == .Loop || (is_break && kind == .Switch)
		if !matches {
			continue
		}
		left := leave(f, f.frames[i].defers)
		if is_break {
			append(&f.frames[i].breaks, left)
		} else {
			append(&f.frames[i].continues, left)
		}
		return
	}
}

push_frame :: proc(f: ^Flow, kind: Frame_Kind, label: ^ast.Expr) {
	append(&f.frames, Frame{kind = kind, label = label_text(label), defers = len(f.defers)})
}

join_all :: proc(state: State, others: []State) -> State {
	out := state
	for other in others {
		out = join(out, other)
	}
	return out
}

label_text :: proc(label: ^ast.Expr) -> string {
	if label == nil {
		return ""
	}
	ident, ok := label.derived.(^ast.Ident)
	return ok ? ident.name : ""
}

// --- statements ---

exec_block :: proc(f: ^Flow, stmts: []^ast.Stmt) {
	base := len(f.defers)
	for stmt in stmts {
		exec(f, stmt)
	}
	run_defers(f, base)
	resize(&f.defers, base)
}

exec :: proc(f: ^Flow, stmt: ^ast.Stmt) {
	if stmt == nil || f.state.dead {
		return
	}
	#partial switch s in stmt.derived {
	case ^ast.Block_Stmt:
		push_frame(f, .Block, s.label)
		exec_block(f, s.stmts)
		f.state = join_all(f.state, pop(&f.frames).breaks[:])
	case ^ast.Expr_Stmt:
		eval(f, s.expr, .Discard)
	case ^ast.Tag_Stmt:
		exec(f, s.stmt)
	case ^ast.Using_Stmt:
		for expr in s.list {
			eval(f, expr, .Base)
		}
	case ^ast.Value_Decl:
		if s.is_mutable && !is_static(s) {
			assign(f, s.names, s.values)
		}
	case ^ast.Assign_Stmt:
		if s.op.kind != .Eq {
			for target in s.lhs {
				eval(f, target) // `x += 1` reads x first
			}
		}
		assign(f, s.lhs, s.rhs)
	case ^ast.Defer_Stmt:
		append(&f.defers, s.stmt)
	case ^ast.Return_Stmt:
		for result in s.results {
			eval(f, result, .Return)
		}
		emit(f, {kind = .Return, results = s.results})
		f.returning = s.results
		settle_results(f, s.results)
		run_defers(f, 0)
		emit(f, {kind = .Exit, at = s.pos.offset})
		f.returning = nil
		f.settled = nil
		f.state.dead = true
	case ^ast.Branch_Stmt:
		// `fallthrough` ends its clause, and exec_clauses carries the state on
		if s.tok.kind == .Break || s.tok.kind == .Continue {
			branch(f, s.tok.kind == .Break, s.label != nil ? s.label.name : "")
			f.state.dead = true
		}
	case ^ast.If_Stmt:
		exec_if(f, s)
	case ^ast.When_Stmt:
		exec_when(f, s)
	case ^ast.For_Stmt:
		exec_block_scope(f, s.init, s, proc(f: ^Flow, stmt: ^ast.Stmt) {
			s := stmt.derived.(^ast.For_Stmt)
			exec_loop(f, {label = s.label, cond = s.cond, post = s.post, body = s.body})
		})
	case ^ast.Range_Stmt:
		eval(f, s.expr, .Index)
		exec_loop(f, {label = s.label, vals = s.vals, over = s.expr, body = s.body, ranged = true})
	case ^ast.Unroll_Range_Stmt:
		eval(f, s.expr, .Index)
		exec_loop(f, {label = s.label, over = s.expr, body = s.body, ranged = true})
	case ^ast.Switch_Stmt:
		exec_block_scope(f, s.init, s, proc(f: ^Flow, stmt: ^ast.Stmt) {
			s := stmt.derived.(^ast.Switch_Stmt)
			eval(f, s.cond)
			exec_clauses(f, s.label, s.body)
		})
	case ^ast.Type_Switch_Stmt:
		if tag, ok := s.tag.derived.(^ast.Assign_Stmt); ok {
			assign(f, tag.lhs, tag.rhs)
		} else {
			eval(f, s.expr)
		}
		exec_clauses(f, s.label, s.body)
	}
	// Declarations of constants, types and procedures do nothing when run.
}

// Runs `init` and then `rest`, in a scope of their own.
exec_block_scope :: proc(f: ^Flow, init, stmt: ^ast.Stmt, rest: proc(f: ^Flow, stmt: ^ast.Stmt)) {
	base := len(f.defers)
	exec(f, init)
	rest(f, stmt)
	run_defers(f, base)
	resize(&f.defers, base)
}

is_static :: proc(decl: ^ast.Value_Decl) -> bool {
	for attribute in decl.attributes {
		for elem in attribute.elems {
			if ident, ok := elem.derived.(^ast.Ident); ok && ident.name == "static" {
				return true
			}
		}
	}
	return false
}

assign :: proc(f: ^Flow, targets, values: []^ast.Expr) {
	for value in values {
		eval(f, value)
	}
	for target in targets {
		eval_target(f, target)
	}
	for target in targets {
		if place, ok := place_of(f.c, target); ok {
			delete_key(&f.settled, place) // a deferred statement gave the result a new value
		}
	}
	if f.state.dead {
		return
	}
	writes := make([dynamic]Event)
	for target, i in targets {
		e := Event {
			kind = .Write,
			node = target,
		}
		if len(values) == len(targets) {
			e.rhs = values[i]
		} else if len(values) == 1 {
			e.rhs = values[0]
			e.result = i
			e.several = true
		}
		if source, ok := place_of(f.c, e.rhs); ok {
			e.rhs_fact, e.has_fact = f.state.facts[source]
		}
		e.place, e.has_place = place_of(f.c, target)
		if e.has_place {
			e.old_fact, e.had_old = f.state.facts[e.place]
		}
		append(&writes, e)
	}
	for e in writes {
		if e.has_place {
			forget(&f.state, e.place)
		}
	}
	for e in writes {
		emit(f, e)
	}
}

exec_if :: proc(f: ^Flow, s: ^ast.If_Stmt) {
	base := len(f.defers)
	push_frame(f, .Block, s.label)
	exec(f, s.init)
	eval(f, s.cond)
	if holds, known := settled_truth(f, s.cond); known {
		exec(f, holds ? s.body : s.else_stmt)
	} else {
		before := clone_state(f.state)
		exec(f, s.body)
		after_body := f.state
		f.state = before
		exec(f, s.else_stmt)
		f.state = join(after_body, f.state)
	}
	run_defers(f, base)
	resize(&f.defers, base)
	f.state = join_all(f.state, pop(&f.frames).breaks[:])
}

// `when` picks a branch at compile time and makes no scope: a `defer` in it belongs to the block around it.
exec_when :: proc(f: ^Flow, s: ^ast.When_Stmt) {
	run_open :: proc(f: ^Flow, stmt: ^ast.Stmt) {
		if block, ok := stmt.derived.(^ast.Block_Stmt); ok {
			for inner in block.stmts {
				exec(f, inner)
			}
		} else {
			exec(f, stmt)
		}
	}
	if !is_inactive(f.c, s.body) {
		run_open(f, s.body)
	} else if s.else_stmt != nil {
		run_open(f, s.else_stmt)
	}
}

Loop :: struct {
	label:  ^ast.Expr,
	cond:   ^ast.Expr,
	post:   ^ast.Stmt,
	body:   ^ast.Stmt,
	vals:   []^ast.Expr,
	over:   ^ast.Expr,
	ranged: bool,
}

LOOP_PASSES :: 2

exec_loop :: proc(f: ^Flow, loop: Loop) {
	push_frame(f, .Loop, loop.label)
	exits: [dynamic]State
	for _ in 0 ..< LOOP_PASSES {
		start := clone_state(f.state)
		eval(f, loop.cond)
		if loop.ranged || loop.cond != nil {
			append(&exits, clone_state(f.state))
		}
		bind_loop_values(f, loop)
		exec(f, loop.body)
		frame := &f.frames[len(f.frames) - 1]
		f.state = join_all(f.state, frame.continues[:])
		clear(&frame.continues)
		exec(f, loop.post)
		f.state = join(start, f.state)
	}
	if !loop.ranged {
		eval(f, loop.cond)
	}
	if loop.ranged || loop.cond != nil {
		append(&exits, clone_state(f.state))
	}
	f.state = join_all(State{dead = true}, exits[:])
	f.state = join_all(f.state, pop(&f.frames).breaks[:])
}

bind_loop_values :: proc(f: ^Flow, loop: Loop) {
	for val, i in loop.vals {
		if val == nil {
			continue
		}
		name := val
		by_ref := false
		if unary, ok := val.derived.(^ast.Unary_Expr); ok && unary.op.kind == .And {
			name = unary.expr
			by_ref = true
		}
		place := place_of(f.c, name) or_continue
		forget(&f.state, place)
		emit(
			f,
			{
				kind = .Write,
				node = name,
				place = place,
				has_place = true,
				rhs = loop.over,
				result = i,
				ranged = true,
				by_ref = by_ref,
			},
		)
	}
}

exec_clauses :: proc(f: ^Flow, label: ^ast.Expr, body: ^ast.Stmt) {
	block, ok := body.derived.(^ast.Block_Stmt)
	if !ok {
		return
	}
	push_frame(f, .Switch, label)
	entry := clone_state(f.state)
	after := State {
		dead = true,
	}
	fell := after
	has_default := false
	for stmt in block.stmts {
		clause := stmt.derived.(^ast.Case_Clause) or_continue
		has_default ||= len(clause.list) == 0
		f.state = clone_state(entry)
		for expr in clause.list {
			eval(f, expr)
		}
		f.state = join(f.state, fell)
		exec_block(f, clause.body)
		if ends_in_fallthrough(clause.body) {
			fell = f.state
		} else {
			after = join(after, f.state)
			fell = {
				dead = true,
			}
		}
	}
	if !has_default {
		after = join(after, entry)
	}
	f.state = join_all(after, pop(&f.frames).breaks[:])
}

ends_in_fallthrough :: proc(stmts: []^ast.Stmt) -> bool {
	if len(stmts) == 0 {
		return false
	}
	last, ok := stmts[len(stmts) - 1].derived.(^ast.Branch_Stmt)
	return ok && last.tok.kind == .Fallthrough
}
