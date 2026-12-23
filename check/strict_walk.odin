package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:strings"

// ---- Statements ----

walk_stmt :: proc(w: ^Walker, stmt: ^ast.Stmt) {
	if stmt == nil || !w.s.reachable || is_inactive(w.c, stmt) {
		return
	}
	if .No_Bounds_Check in stmt.state_flags {
		no(w, stmt, "#no_bounds_check: an index out of range is not caught")
	}
	if .No_Type_Assert in stmt.state_flags {
		no(w, stmt, "#no_type_assert: a wrong type is not caught")
	}
	#partial switch n in stmt.derived {
	case ^ast.Empty_Stmt:
	case ^ast.Expr_Stmt:
		values_of(w, n.expr)
	case ^ast.Block_Stmt:
		label := n.label == nil ? "" : text_of(w.c, n.label)
		if label != "" {
			push_target(w, label, .Label)
		}
		walk_block(w, n.stmts)
		if label != "" {
			t := pop(&w.targets)
			join_states(w, t.breaks[:])
		}
	case ^ast.Value_Decl:
		walk_decl(w, n)
	case ^ast.Assign_Stmt:
		walk_assign(w, n)
	case ^ast.If_Stmt:
		start := len(w.scope)
		label := n.label == nil ? "" : text_of(w.c, n.label)
		push_target(w, label, .Label)
		defers := len(w.defers)
		walk_stmt(w, n.init)
		value_of(w, n.cond)
		other := copy_state(w.s)
		walk_stmt(w, n.body)
		then := w.s
		w.s = other
		walk_stmt(w, n.else_stmt)
		w.s = join_state(w, then, w.s)
		t := pop(&w.targets)
		join_states(w, t.breaks[:])
		leave_scope(w, start, defers)
	case ^ast.When_Stmt:
		if !is_inactive(w.c, n.body) {
			// Its declarations belong to the block around it.
			if block, is_block := n.body.derived.(^ast.Block_Stmt); is_block {
				for inner in block.stmts {
					walk_stmt(w, inner)
				}
			}
		} else if n.else_stmt != nil {
			if block, is_block := n.else_stmt.derived.(^ast.Block_Stmt); is_block {
				for inner in block.stmts {
					walk_stmt(w, inner)
				}
			} else {
				walk_stmt(w, n.else_stmt)
			}
		}
	case ^ast.Return_Stmt:
		values: [dynamic]Value
		for result, i in n.results {
			want := w.p.results[i].type if i < len(w.p.results) else ""
			for v in values_of(w, result, want, len(n.results) == 1 ? len(w.p.results) : 1) {
				append(&values, v)
			}
		}
		leave_proc(w, values[:], n)
		w.s.reachable = false
	case ^ast.Defer_Stmt:
		append(&w.defers, n.stmt)
	case ^ast.For_Stmt:
		walk_for(w, n)
	case ^ast.Range_Stmt:
		walk_range(w, n, n.label, n.vals, n.expr, n.body)
	case ^ast.Unroll_Range_Stmt:
		vals: [dynamic]^ast.Expr
		append(&vals, n.val0)
		if n.val1 != nil {
			append(&vals, n.val1)
		}
		walk_range(w, n, n.label, vals[:], n.expr, n.body)
	case ^ast.Switch_Stmt:
		walk_switch(w, n)
	case ^ast.Type_Switch_Stmt:
		walk_type_switch(w, n)
	case ^ast.Branch_Stmt:
		walk_branch(w, n)
	case ^ast.Tag_Stmt:
		if n.name == "no_bounds_check" || n.name == "no_type_assert" {
			no(w, n, "#%s: what it lets through is not caught", n.name)
		}
		walk_stmt(w, n.stmt)
	case:
		no(w, stmt, "strict mode does not know this statement")
	}
}

walk_block :: proc(w: ^Walker, stmts: []^ast.Stmt) {
	start, defers := len(w.scope), len(w.defers)
	for stmt in stmts {
		walk_stmt(w, stmt)
	}
	leave_scope(w, start, defers)
}

// Runs the defers of a block and ends its variables.
leave_scope :: proc(w: ^Walker, scope, defers: int) {
	if w.s.reachable {
		strict_defers(w, defers)
		end_vars(w, scope)
	}
	resize(&w.defers, defers)
	resize(&w.scope, scope)
}

strict_defers :: proc(w: ^Walker, first: int) {
	list := make([]^ast.Stmt, len(w.defers) - first)
	copy(list, w.defers[first:])
	#reverse for d in list {
		walk_stmt(w, d)
	}
}

end_vars :: proc(w: ^Walker, first: int) {
	for id in w.scope[first:] {
		for other, &v in w.s.vars {
			for r in v.roots {
				if other != id && r.var == id && v.killed == "" {
					v.killed = "out of scope with its owner"
				}
			}
		}
		delete_key(&w.s.vars, id)
		for d in keys_of(w.s.dead) {
			if d.var == id {
				delete_key(&w.s.dead, d)
			}
		}
	}
}

declare :: proc(w: ^Walker, id: i32) {
	w.s.vars[id] = {
		owned = true,
	}
	append(&w.scope, id)
}

// An unnamed variable for a value that needs a place. It lives as long as the block.
hold :: proc(w: ^Walker, v: Value, node: ^ast.Node) -> Spot {
	p := Spot{node_var(w, node, false), ""}
	declare(w, p.var)
	if kind(w, v.type) != .Plain {
		store(w, {p}, v.type, v, node)
	}
	return p
}

// The unnamed variable of a node: the same one each time the node is walked.
node_var :: proc(w: ^Walker, node: ^ast.Node, is_literal: bool) -> i32 {
	key := Node_Var{node, is_literal}
	if key not_in w.node_vars {
		w.node_vars[key] = STACK - i32(len(w.node_vars))
	}
	return w.node_vars[key]
}

push_target :: proc(w: ^Walker, label: string, kind: Target_Kind) {
	append(&w.targets, Target{label = label, kind = kind, defers = len(w.defers), scope = len(w.scope)})
}

join_states :: proc(w: ^Walker, states: []Strict_State) {
	for s in states {
		w.s = join_state(w, w.s, s)
	}
}

walk_branch :: proc(w: ^Walker, n: ^ast.Branch_Stmt) {
	if n.tok.kind == .Fallthrough {
		return // walk_switch looks for it
	}
	leave_to(w, n, n.tok.kind == .Continue, n.label == nil ? "" : n.label.name)
	w.s.reachable = false
}

// Records the state for the end of a loop or switch, and leaves w.s as it was.
leave_to :: proc(w: ^Walker, node: ^ast.Node, is_continue: bool, label: string) {
	#reverse for &t in w.targets {
		is_target := t.kind == .Loop || t.kind == .Switch && !is_continue
		if label != "" {
			is_target = t.label == label
		}
		if !is_target {
			continue
		}
		saved := copy_state(w.s)
		events := len(w.events)
		strict_defers(w, t.defers)
		end_vars(w, t.scope)
		append(&t.continues if is_continue else &t.breaks, w.s)
		w.s = saved
		resize(&w.events, events)
		return
	}
	no(w, node, "strict mode cannot tell where this goes")
}

walk_decl :: proc(w: ^Walker, n: ^ast.Value_Decl) {
	if !n.is_mutable {
		return // constants, types and procedures, which are checked on their own
	}
	if n.is_using {
		no(w, n, "`using` gives what is in it two names")
	}
	is_static: bool
	for attribute in n.attributes {
		for elem in attribute.elems {
			is_static ||= text_of(w.c, elem) == "static" || text_of(w.c, elem) == "thread_local"
		}
	}
	values: [dynamic]Value
	want := written_type(w.c, n.type)
	for value, i in n.values {
		wanted := want
		if want == "" && i < len(n.names) {
			wanted = entity_type(w.c, entity_at(w.c, n.names[i].pos.offset))
		}
		append(&values, ..values_of(w, value, wanted, len(n.values) == 1 ? len(n.names) : 1))
	}
	for name, i in n.names {
		if text_of(w.c, name) == "_" {
			continue
		}
		id := entity_at(w.c, name.pos.offset)
		type := entity_type(w.c, id)
		if type == "" {
			type = want
		}
		if is_static {
			if kind(w, type) != .Plain {
				no(w, n, "%s: a static variable that holds references outlives what it points to", text_of(w.c, name))
			}
			continue // not known as a variable: a global
		}
		declare(w, id)
		v := values[i] if i < len(values) else Value{type = type, empty = true, at = len(w.events)}
		if i >= len(values) && len(values) > 0 {
			no(w, n, "strict mode cannot tell what %s gets", text_of(w.c, name))
		}
		store(w, {{id, ""}}, type, v, name)
	}
}

walk_assign :: proc(w: ^Walker, n: ^ast.Assign_Stmt) {
	Target_Place :: struct {
		at:     Value,
		type:   string,
		static: bool,
		skip:   bool,
	}
	if n.op.kind != .Eq {
		// `x += y`: on plain values only.
		for e in n.lhs {
			places, type, _ := places_of(w, e)
			v := read_spots(w, places, type, e)
			if kind(w, v.type) != .Plain {
				no(w, n, "strict mode does not know this on a %s", v.type)
			}
			value_of(w, n.rhs[0], type)
		}
		return
	}
	targets := make([]Target_Place, len(n.lhs))
	for e, i in n.lhs {
		if text_of(w.c, e) == "_" {
			targets[i].skip = true
			continue
		}
		if index, is_index := ast.unparen_expr(e).derived.(^ast.Index_Expr); is_index {
			base, base_type, _ := places_of(w, index.expr)
			base, base_type = through_pointer(w, base, base_type, index)
			if strings.has_prefix(shape(w, base_type), "map[") {
				key := value_of(w, index.index)
				take(w, key, index.index, "stored elsewhere")
				for p in base {
					change(w, p, e, "given a new key")
				}
			}
		}
		places, type, static := places_of(w, e)
		targets[i] = {{roots = places, at = len(w.events)}, type, static, false}
	}
	values: [dynamic]Value
	for e, i in n.rhs {
		want := targets[i].type if i < len(targets) else ""
		append(&values, ..values_of(w, e, want, len(n.rhs) == 1 ? len(n.lhs) : 1))
	}
	if len(values) < len(targets) {
		no(w, n, "strict mode cannot tell what this assigns")
		return
	}
	for t, i in targets {
		if t.skip {
			continue
		}
		still_good(w, t.at, n.lhs[i])
	}
	// The right side is read in full before anything is stored.
	taken := make([]Value, len(targets))
	for t, i in targets {
		taken[i] = values[i]
		if t.skip || t.static || kind(w, t.type) == .Plain || len(targets) == 1 {
			continue
		}
		outside := false
		for p in t.at.roots {
			outside ||= !local_storage(w, p)
		}
		if outside && take(w, values[i], n.rhs[min(i, len(n.rhs) - 1)], "stored elsewhere") {
			taken[i] = {
				type  = values[i].type,
				fresh = true,
				at    = len(w.events),
			}
		}
	}
	for t, i in targets {
		if !t.skip {
			store(w, t.at.roots, t.type, taken[i], n.lhs[i], t.static)
		}
	}
}

@(private = "file")
rename_token :: proc(w: ^Walker, from, to: string) {
	rename :: proc(p: Spot, from, to: string) -> Spot {
		if !strings.contains(p.path, from) {
			return p
		}
		out := Spot{p.var, ""}
		for rest := p.path; rest != ""; {
			token: string
			token, rest = next_token(rest)
			out.path = strings.concatenate({out.path, to if token == from else token})
		}
		return out
	}
	for _, &v in w.s.vars {
		for r in keys_of(v.roots) {
			if q := rename(r, from, to); q != r {
				delete_key(&v.roots, r)
				v.roots[q] = true
			}
		}
	}
	for d in keys_of(w.s.dead) {
		if q := rename(d, from, to); q != d {
			why := w.s.dead[d]
			delete_key(&w.s.dead, d)
			w.s.dead[q] = why
		}
	}
}

// Walks a loop until its start state holds for every iteration, then once more to report.
@(private = "file")
loop :: proc(w: ^Walker, node: ^ast.Node, label: ^ast.Expr, once: proc(w: ^Walker, node: ^ast.Node), after: proc(w: ^Walker, node: ^ast.Node), endless: bool) {
	entry := copy_state(w.s)
	quiet, events := w.quiet, len(w.events)
	w.quiet = true
	name := label == nil ? "" : text_of(w.c, label)
	for round := 0; ; round += 1 {
		if round == MAX_ROUNDS {
			fail("strict: a loop does not settle:", w.c.file.fullpath, node.pos.line)
		}
		w.s = copy_state(entry)
		resize(&w.events, events)
		push_target(w, name, .Loop)
		start := len(w.scope)
		once(w, node)
		resize(&w.scope, start)
		t := pop(&w.targets)
		join_states(w, t.continues[:])
		if after != nil && w.s.reachable {
			after(w, node)
		}
		next := join_state(w, entry, w.s)
		settled := same_state(entry, next)
		if settled && w.quiet == quiet {
			w.s = copy_state(entry)
			w.s.reachable = !endless && entry.reachable
			join_states(w, t.breaks[:])
			return
		}
		if settled {
			w.quiet = quiet
			if quiet {
				w.s = copy_state(entry)
				w.s.reachable = !endless && entry.reachable
				join_states(w, t.breaks[:])
				return
			}
		}
		entry = next
	}
}

@(private = "file")
walk_for :: proc(w: ^Walker, n: ^ast.For_Stmt) {
	start, defers := len(w.scope), len(w.defers)
	walk_stmt(w, n.init)
	once :: proc(w: ^Walker, node: ^ast.Node) {
		n := node.derived.(^ast.For_Stmt)
		if n.cond != nil {
			value_of(w, n.cond)
		}
		walk_stmt(w, n.body)
	}
	after :: proc(w: ^Walker, node: ^ast.Node) {
		walk_stmt(w, node.derived.(^ast.For_Stmt).post)
	}
	loop(w, n, n.label, once, after, n.cond == nil)
	leave_scope(w, start, defers)
}

// Ranges over a container are told apart by the state of the walker, as the loop runs its body more than once.
@(private = "file")
Range :: struct {
	node:     ^ast.Node,
	vals:     []^ast.Expr,
	expr:     ^ast.Expr,
	body:     ^ast.Stmt,
	elements: []Spot, // of the current iteration
	keys:     []Spot,
	type:     string,
	key_type: string,
	plain:    bool, // over numbers
	iterator: bool,
	borrow:   i32,
}

@(private = "file")
walk_range :: proc(w: ^Walker, node: ^ast.Node, label: ^ast.Expr, vals: []^ast.Expr, expr: ^ast.Expr, body: ^ast.Stmt) {
	start, defers := len(w.scope), len(w.defers)
	r := Range {
		node   = node,
		vals   = vals,
		expr   = expr,
		body   = body,
		borrow = LOOP - i32(node.pos.offset),
	}
	source := ast.unparen_expr(expr)
	call, is_call := source.derived.(^ast.Call_Expr)
	binary, is_binary := source.derived.(^ast.Binary_Expr)
	container: []Spot
	switch {
	case is_binary && (binary.op.kind == .Range_Half || binary.op.kind == .Range_Full):
		value_of(w, binary.left)
		value_of(w, binary.right)
		r.plain = true
	case is_type_expr(w.c, source):
		r.plain = true
	case is_call && len(result_types(w.c, call)) > 1:
		r.iterator = true
	case:
		places, type, static := places_of(w, source)
		if static {
			places = held_place({GLOBAL, ""})
		}
		places, type = through_pointer(w, places, type, source)
		t := shape(w, type)
		switch {
		case kind(w, type) == .Plain && !strings.has_prefix(t, "["):
			read_spots(w, places, type, source)
			r.plain = true
		case strings.has_prefix(t, "[dynamic]"), strings.has_prefix(t, "map["):
			for p in places {
				check_alive(w, p, source, false)
			}
			v := read_spots(w, places, type, source, false)
			container = v.static ? held_place({GLOBAL, ""}) : v.roots
		case kind(w, type) == .Ref:
			v := read_spots(w, places, type, source, false)
			container = v.static ? held_place({GLOBAL, ""}) : v.roots
		case strings.has_prefix(t, "["):
			container = places
		case:
			no(w, source, "strict mode does not know how to go over a %s", type)
			return
		}
		if container != nil {
			token := fmt.aprintf("#~%d", node.pos.offset)
			r.elements = at_paths(container, token)
			r.type = element_type(t)
			if t == "string" || t == "cstring" {
				r.type = "rune"
			}
			if strings.has_prefix(t, "map[") {
				r.type = t[4:matching_square(t, 3)]
				r.key_type = element_type(t)
				r.keys = at_paths(r.elements, ".val")
				r.elements = at_paths(r.elements, ".key")
			}
			w.names[r.borrow] = "what the loop goes over"
			declare(w, r.borrow)
			var := &w.s.vars[r.borrow]
			var.owned = false
			for p in container {
				if p.var != GLOBAL {
					var.roots[p] = true
				}
			}
		}
	}
	append(&range_stack, r)
	once :: proc(w: ^Walker, node: ^ast.Node) {
		r := range_stack[len(range_stack) - 1]
		start := len(w.scope)
		if r.iterator {
			values := values_of(w, r.expr, "", 2)
			for e, i in r.vals {
				bind(w, e, values[i] if i < len(values) else {type = "int"}, nil, "")
			}
		} else {
			for e, i in r.vals {
				switch {
				case r.plain || r.keys == nil && i == 1:
					bind(w, e, {type = "int"}, nil, "")
				case i == 0:
					bind(w, e, {}, r.elements, r.type)
				case:
					bind(w, e, {}, r.keys, r.key_type)
				}
			}
		}
		walk_stmt(w, r.body)
		if w.s.reachable {
			end_vars(w, start)
		}
	}
	after :: proc(w: ^Walker, node: ^ast.Node) {
		r := range_stack[len(range_stack) - 1]
		if v, known := w.s.vars[r.borrow]; known && v.killed != "" {
			no(w, r.node, "the loop goes on over %s, which was %s", names_of(w, keys_of(v.roots)), v.killed)
		}
		token := fmt.aprintf("#~%d", r.node.pos.offset)
		earlier := fmt.aprintf("#-%d", r.node.pos.offset)
		rename_token(w, token, earlier)
	}
	loop(w, node, label, once, after, false)
	pop(&range_stack)
	rename_token(w, fmt.aprintf("#~%d", node.pos.offset), "#")
	rename_token(w, fmt.aprintf("#-%d", node.pos.offset), "#")
	leave_scope(w, start, defers)
}

@(private = "file")
range_stack: [dynamic]Range

// Names the current element. A plain copy of it is an ordinary variable, anything else another name for the place.
@(private = "file")
bind :: proc(w: ^Walker, e: ^ast.Expr, v: Value, places: []Spot, type: string) {
	name := e
	by_ref: bool
	if unary, is_unary := e.derived.(^ast.Unary_Expr); is_unary {
		name, by_ref = unary.expr, true
	}
	if text_of(w.c, name) == "_" {
		return
	}
	id := entity_at(w.c, name.pos.offset)
	declare(w, id)
	if places == nil {
		if kind(w, v.type) != .Plain {
			store(w, {{id, ""}}, v.type, v, name)
		}
		return
	}
	k := kind(w, type)
	if k == .Unknown || k == .Raw {
		no(w, name, "strict mode cannot follow a %s", type == "" ? "value of a type it does not know" : type)
		return
	}
	if !by_ref && k == .Plain {
		return
	}
	var := &w.s.vars[id]
	var.owned = false
	var.by_ref = true
	for p in places {
		var.roots[p] = true
	}
}

// Walks the clauses of a switch, each from the state at its start.
@(private = "file")
walk_clauses :: proc(w: ^Walker, body: ^ast.Stmt, label: ^ast.Expr, each: proc(w: ^Walker, clause: ^ast.Case_Clause, data: rawptr), data: rawptr) {
	block, is_block := body.derived.(^ast.Block_Stmt)
	if !is_block {
		no(w, body, "strict mode does not know this switch")
		return
	}
	push_target(w, label == nil ? "" : text_of(w.c, label), .Switch)
	entry := copy_state(w.s)
	out := Strict_State{}
	fall := Strict_State{}
	has_default: bool
	for stmt in block.stmts {
		clause, is_clause := stmt.derived.(^ast.Case_Clause)
		if !is_clause {
			continue
		}
		has_default ||= len(clause.list) == 0
		w.s = copy_state(entry)
		start, defers := len(w.scope), len(w.defers)
		each(w, clause, data)
		w.s = join_state(w, w.s, fall)
		for inner in clause.body {
			walk_stmt(w, inner)
		}
		leave_scope(w, start, defers)
		falls := false
		if len(clause.body) > 0 {
			last, is_branch := clause.body[len(clause.body) - 1].derived.(^ast.Branch_Stmt)
			falls = is_branch && last.tok.kind == .Fallthrough
		}
		fall = {}
		if falls {
			fall = w.s
		} else {
			out = join_state(w, out, w.s)
		}
	}
	w.s = out
	if !has_default {
		w.s = join_state(w, w.s, entry)
	}
	t := pop(&w.targets)
	join_states(w, t.breaks[:])
	if label != nil {
		t = pop(&w.targets)
		join_states(w, t.breaks[:])
	}
}

@(private = "file")
walk_switch :: proc(w: ^Walker, n: ^ast.Switch_Stmt) {
	start, defers := len(w.scope), len(w.defers)
	walk_stmt(w, n.init)
	if n.cond != nil {
		value_of(w, n.cond)
	}
	each :: proc(w: ^Walker, clause: ^ast.Case_Clause, data: rawptr) {
		for e in clause.list {
			value_of(w, e)
		}
	}
	walk_clauses(w, n.body, n.label, each, nil)
	leave_scope(w, start, defers)
}

@(private = "file")
walk_type_switch :: proc(w: ^Walker, n: ^ast.Type_Switch_Stmt) {
	start, defers := len(w.scope), len(w.defers)
	Switched :: struct {
		name:   string,
		places: []Spot,
		type:   string,
	}
	k: Switched
	subject := n.expr
	if tag, is_assign := n.tag.derived.(^ast.Assign_Stmt); is_assign && len(tag.rhs) == 1 {
		subject = tag.rhs[0]
		if len(tag.lhs) == 1 {
			name := tag.lhs[0]
			if unary, is_unary := name.derived.(^ast.Unary_Expr); is_unary {
				name = unary.expr
			}
			k.name = text_of(w.c, name)
		}
	}
	static: bool
	k.places, k.type, static = places_of(w, subject)
	if static {
		k.places = held_place({GLOBAL, ""})
	}
	k.places, k.type = through_pointer(w, k.places, k.type, subject)
	for p in k.places {
		check_alive(w, p, subject, false)
	}
	outer, had := w.bound[k.name]
	each :: proc(w: ^Walker, clause: ^ast.Case_Clause, data: rawptr) {
		k := (^Switched)(data)
		if k.name == "" || k.name == "_" {
			return
		}
		b := Bound{BINDING - i32(clause.pos.offset), k.type}
		places := k.places
		if len(clause.list) == 1 && text_of(w.c, clause.list[0]) != "nil" {
			b.type = written_type(w.c, clause.list[0])
			places = at_paths(places, "!")
		}
		w.bound[k.name] = b
		w.names[b.var] = k.name
		declare(w, b.var)
		var := &w.s.vars[b.var]
		var.owned = false
		var.by_ref = true
		for p in places {
			var.roots[p] = true
		}
	}
	walk_clauses(w, n.body, n.label, each, &k)
	delete_key(&w.bound, k.name)
	if had {
		w.bound[k.name] = outer
	}
	leave_scope(w, start, defers)
}

// ---- Places ----

// A type written out, without what does not change how it is used.
shape :: proc(w: ^Walker, type: string) -> string {
	t := spelled_out(&w.types, type)
	return strings.trim_prefix(t, "distinct ")
}

matching_square :: proc(s: string, open: int) -> int {
	depth := 0
	for i in open ..< len(s) {
		switch s[i] {
		case '[':
			depth += 1
		case ']':
			depth -= 1
			if depth == 0 {
				return i
			}
		}
	}
	return len(s)
}

// Where a pointer or slice in these places points.
target_of :: proc(w: ^Walker, places: []Spot, type: string, static: bool, node: ^ast.Node) -> []Spot {
	if static {
		return held_place({GLOBAL, ""})
	}
	v := read_spots(w, places, type, node, false)
	if v.static && len(v.roots) == 0 {
		return held_place({GLOBAL, ""})
	}
	return v.roots
}

// Follows `p.x` and `p[i]` through the pointer `p`.
through_pointer :: proc(w: ^Walker, places: []Spot, type: string, node: ^ast.Node, static := false) -> ([]Spot, string) {
	t := shape(w, type)
	if !strings.has_prefix(t, "^") {
		return places, type
	}
	return target_of(w, places, type, static, node), t[1:]
}

// The storage an expression names. `static`: it is a field marked `// static`.
places_of :: proc(w: ^Walker, e: ^ast.Expr) -> (places: []Spot, type: string, static: bool) {
	one :: proc(p: Spot) -> []Spot {
		out := make([]Spot, 1)
		out[0] = p
		return out
	}
	#partial switch n in e.derived {
	case ^ast.Paren_Expr:
		return places_of(w, n.expr)
	case ^ast.Ident:
		id := entity_at(w.c, n.pos.offset)
		type = entity_type(w.c, id)
		if b, is_bound := w.bound[n.name]; is_bound && id not_in w.s.vars && (type == "" || b.type == type) {
			id, type = b.var, b.type
		}
		v, known := w.s.vars[id]
		if !known {
			named := entity(w.c, id) or_else nil
			if named == nil || named.kind != .Variable {
				break // a constant
			}
			return one({GLOBAL, ""}), type, false
		}
		if v.by_ref {
			if v.killed != "" {
				no(w, e, "%s is in %s, which was %s", n.name, names_of(w, keys_of(v.roots)), v.killed)
			}
			for r in v.roots {
				static ||= r.var == GLOBAL
			}
			return keys_of(v.roots), type, static && kind(w, type) != .Plain
		}
		return one({id, ""}), type, false
	case ^ast.Selector_Expr:
		if base, is_ident := n.expr.derived.(^ast.Ident); is_ident {
			named := entity(w.c, entity_at(w.c, base.pos.offset)) or_else nil
			if named != nil && named.kind == .Import {
				field := entity(w.c, entity_at(w.c, n.field.pos.offset)) or_else nil
				if field == nil || field.kind != .Variable {
					break
				}
				return one({GLOBAL, ""}), entity_type(w.c, entity_at(w.c, n.field.pos.offset)), false
			}
			if named != nil && named.kind == .Type {
				break
			}
		}
		if _, is_context := n.expr.derived.(^ast.Implicit); is_context {
			break
		}
		base, base_type, base_static := places_of(w, n.expr)
		base, base_type = through_pointer(w, base, base_type, n.expr, base_static)
		field := entity_at(w.c, n.field.pos.offset)
		type = entity_type(w.c, field)
		if type == "" {
			// `v.x` or `v.xyz` on a small array
			t := shape(w, base_type)
			if kind(w, base_type) != .Plain {
				no(w, e, "strict mode does not know this field")
			}
			type = element_type(t) if strings.has_prefix(t, "[") else "f64"
			if len(n.field.name) > 1 && strings.has_prefix(t, "[") {
				type = fmt.aprintf("[%d]%s", len(n.field.name), type)
			}
			return at_paths(base, "#"), type, false
		}
		return at_paths(base, strings.concatenate({".", n.field.name})), type, w.types.static[field]
	case ^ast.Deref_Expr:
		base, base_type, base_static := places_of(w, n.expr)
		t := shape(w, base_type)
		if !strings.has_prefix(t, "^") {
			no(w, e, "strict mode cannot follow this pointer")
			return base, "", false
		}
		return target_of(w, base, base_type, base_static, n.expr), t[1:], false
	case ^ast.Index_Expr:
		base, base_type, base_static := places_of(w, n.expr)
		if strings.has_prefix(shape(w, base_type), "^") {
			base, base_type = through_pointer(w, base, base_type, n.expr, base_static)
			base_static = false
		}
		held := Value{roots = base, at = len(w.events)}
		value_of(w, n.index)
		still_good(w, held, n.expr)
		t := shape(w, base_type)
		switch {
		case t == "string" || t == "untyped string" || t == "cstring":
			return at_paths(target_of(w, base, base_type, base_static, n.expr), "#"), "u8", false
		case strings.has_prefix(t, "matrix["):
			return at_paths(base, "#"), fmt.aprintf("[1]%s", t[matching_square(t, 6) + 1:]), false
		case strings.has_prefix(t, "[^]"):
			no(w, e, "[^]: an index out of range is not caught")
			return base, element_type(t), false
		case strings.has_prefix(t, "[]"), strings.has_prefix(t, "[dynamic]"), strings.has_prefix(t, "map["):
			return at_paths(target_of(w, base, base_type, base_static, n.expr), "#"), element_type(t), false
		case strings.has_prefix(t, "["):
			return at_paths(base, "#"), element_type(t), false
		}
		no(w, e, "strict mode does not know what this index gives")
		return base, "", false
	case ^ast.Matrix_Index_Expr:
		base, base_type, base_static := places_of(w, n.expr)
		base, base_type = through_pointer(w, base, base_type, n.expr, base_static)
		value_of(w, n.row_index)
		value_of(w, n.column_index)
		t := shape(w, base_type)
		return at_paths(base, "#"), t[matching_square(t, 6) + 1:], false
	case ^ast.Type_Assertion:
		base, base_type, base_static := places_of(w, n.expr)
		base, base_type = through_pointer(w, base, base_type, n.expr, base_static)
		type = written_type(w.c, n.type)
		if unary, is_unary := n.type.derived.(^ast.Unary_Expr); is_unary && unary.op.kind == .Question || type == "?" {
			type = ""
			open := strings.index_byte(base_type, '(')
			if open > 0 {
				type = base_type[open + 1:len(base_type) - 1]
				if equals := strings.index_byte(type, '='); equals >= 0 && strings.has_prefix(type, "$") {
					type = type[equals + 1:]
				}
			} else if parts := parts_of(shape(w, base_type)); len(parts) == 1 {
				type = parts[0]
			}
		}
		return at_paths(base, "!"), type, base_static
	}
	v := value_of(w, e)
	return one(hold(w, v, e)), v.type, false
}

// ---- Values ----

plain :: proc(type: string) -> Value {
	return {type = type}
}

value_of :: proc(w: ^Walker, e: ^ast.Expr, want := "") -> Value {
	values := values_of(w, e, want)
	return values[0] if len(values) > 0 else {}
}

merge :: proc(w: ^Walker, a, b: Value, node: ^ast.Node) -> Value {
	if kind(w, a.type) == .Plain && !a.empty || b.empty {
		return a
	}
	if a.empty {
		return b
	}
	out := Value {
		type  = a.type,
		fresh = a.fresh && b.fresh,
		at    = min(a.at, b.at),
		roots = union_places(a.roots, b.roots),
	}
	if a.fresh != b.fresh {
		no(w, node, "this is new memory on one way and not on the other")
	}
	out.static = a.static && b.static
	return out // nothing says which of the two was read, so it cannot be moved
}

// The values of an expression: more than one for a call, or for `x, ok := m[k]` when `count` is 2.
values_of :: proc(w: ^Walker, e: ^ast.Expr, want := "", count := 1) -> []Value {
	if e == nil {
		return nil
	}
	if .No_Bounds_Check in e.state_flags || .No_Type_Assert in e.state_flags {
		no(w, e, "what this lets through is not caught")
	}
	one :: proc(v: Value) -> []Value {
		out := make([]Value, 1)
		out[0] = v
		return out
	}
	with_ok :: proc(v: Value, count: int) -> []Value {
		out := make([]Value, 2 if count == 2 else 1)
		out[0] = v
		if count == 2 {
			out[1] = plain("bool")
		}
		return out
	}
	c := w.c
	now := len(w.events)
	#partial switch n in e.derived {
	case ^ast.Paren_Expr:
		return values_of(w, n.expr, want, count)
	case ^ast.Basic_Lit:
		if n.tok.kind == .String {
			return one({type = "string", static = true, at = now})
		}
		return one(plain(n.tok.kind == .Rune ? "rune" : want != "" && kind(w, want) == .Plain ? want : "untyped number"))
	case ^ast.Basic_Directive:
		return one({type = "string", static = true, at = now})
	case ^ast.Implicit_Selector_Expr:
		return one(plain(want != "" ? want : "untyped enum"))
	case ^ast.Implicit:
		no(w, e, "strict mode does not follow the context")
		return one(plain("int"))
	case ^ast.Undef:
		no(w, e, "---: this memory holds whatever was there before")
		return one({type = want, empty = true, at = now})
	case ^ast.Proc_Lit:
		check_proc_value(w, w.lits[n], e)
		return one(plain("proc()"))
	case ^ast.Ident:
		index := entity_at(c, n.pos.offset)
		named := entity(c, index) or_else nil
		if index not_in w.s.vars && n.name not_in w.bound {
			if named == nil {
				no(w, e, "strict mode does not know %s", n.name)
				return one(plain("int"))
			}
			#partial switch named.kind {
			case .Nil:
				return one({type = want, empty = true, at = now})
			case .Constant, .Type, .Procedure, .Builtin, .Group:
				return one(value_of_name(w, index, e))
			}
		}
		return one(read_expr(w, e))
	case ^ast.Selector_Expr:
		if _, is_context := n.expr.derived.(^ast.Implicit); is_context {
			if n.field.name == "temp_allocator" {
				no(w, e, "strict mode follows context.temp_allocator only as the argument of a call")
			}
			return one(plain(n.field.name == "allocator" || n.field.name == "temp_allocator" ? "Allocator" : entity_type(c, entity_at(c, n.field.pos.offset))))
		}
		if base, is_ident := n.expr.derived.(^ast.Ident); is_ident {
			named := entity(c, entity_at(c, base.pos.offset)) or_else nil
			if named != nil && (named.kind == .Import || named.kind == .Type) && base.name not_in w.bound {
				index := entity_at(c, n.field.pos.offset)
				field := entity(c, index) or_else nil
				if named.kind == .Type {
					return one(plain(named.name))
				}
				if field != nil && field.kind != .Variable {
					return one(value_of_name(w, index, e))
				}
			}
		}
		return one(read_expr(w, e))
	case ^ast.Deref_Expr, ^ast.Matrix_Index_Expr:
		return one(read_expr(w, e))
	case ^ast.Index_Expr:
		if is_type_expr(c, e) {
			return one(plain("typeid"))
		}
		return with_ok(read_expr(w, e), count)
	case ^ast.Type_Assertion:
		return with_ok(read_expr(w, e), count)
	case ^ast.Slice_Expr:
		return one(slice_value(w, n))
	case ^ast.Unary_Expr:
		if n.op.kind != .And {
			return one(plain(value_of(w, n.expr, want).type))
		}
		return with_ok(address_of(w, n, want), count)
	case ^ast.Binary_Expr:
		return one(binary_value(w, n, want))
	case ^ast.Ternary_If_Expr:
		value_of(w, n.cond)
		other := copy_state(w.s)
		a := value_of(w, n.x, want)
		then := w.s
		w.s = other
		b := value_of(w, n.y, want != "" ? want : a.type)
		w.s = join_state(w, then, w.s)
		if a.type == "" || strings.has_prefix(a.type, "untyped") && b.type != "" {
			a.type = b.type
		}
		return one(merge(w, a, b, e))
	case ^ast.Ternary_When_Expr:
		if is_inactive(c, n.x) {
			return values_of(w, n.y, want, count)
		}
		return values_of(w, n.x, want, count)
	case ^ast.Or_Else_Expr:
		a := value_of(w, n.x, want)
		without := copy_state(w.s)
		if _, leaves := ast.unparen_expr(n.y).derived.(^ast.Or_Branch_Expr); leaves {
			no(w, n.y, "strict mode does not know this expression")
		}
		b := value_of(w, n.y, want != "" ? want : a.type)
		w.s = join_state(w, without, w.s)
		return one(merge(w, a, b, e))
	case ^ast.Or_Return_Expr:
		values := values_of(w, n.expr, want, 2)
		if len(values) == 0 {
			return nil
		}
		leave_with_error(w, values[len(values) - 1], n)
		return values[:len(values) - 1]
	case ^ast.Or_Branch_Expr:
		values := values_of(w, n.expr, want, 2)
		if len(values) == 0 {
			return nil
		}
		leave_to(w, n, n.token.kind == .Or_Continue, n.label == nil ? "" : text_of(c, n.label))
		return values[:len(values) - 1]
	case ^ast.Comp_Lit:
		return one(literal_value(w, n, want))
	case ^ast.Call_Expr:
		return call_values(w, n, want)
	case ^ast.Type_Cast:
		return one(cast_value(w, value_of(w, n.expr), written_type(c, n.type), n, n.tok.kind == .Transmute))
	case ^ast.Auto_Cast:
		return one(cast_value(w, value_of(w, n.expr), want, n, false))
	case ^ast.Tag_Expr:
		if n.name == "no_bounds_check" || n.name == "no_type_assert" {
			no(w, n, "#%s: what it lets through is not caught", n.name)
		}
		return values_of(w, n.expr, want, count)
	}
	if is_type_expr(c, e) {
		return one(plain("typeid"))
	}
	no(w, e, "strict mode does not know this expression")
	return one(plain("int"))
}

read_expr :: proc(w: ^Walker, e: ^ast.Expr) -> Value {
	places, type, static := places_of(w, e)
	if static {
		for p in places {
			check_alive(w, p, e, true)
		}
		return {type = type, static = true, at = len(w.events)}
	}
	return read_spots(w, places, type, e)
}

// A constant, type or procedure.
@(private = "file")
value_of_name :: proc(w: ^Walker, index: i32, node: ^ast.Node) -> Value {
	named := &w.c.sem.entities[index]
	type := entity_type(w.c, index)
	#partial switch named.kind {
	case .Constant:
		if type == "untyped string" {
			type = "string"
		}
		return {type = type, static = kind(w, type) != .Plain, at = len(w.events)}
	case .Type:
		return plain("typeid")
	case .Procedure:
		check_proc_value(w, w.procs[{named.file, named.offset}] or_else nil, node)
		return plain("proc()")
	}
	no(w, node, "strict mode does not follow %s as a value", named.name)
	return plain("proc()")
}

// Who calls a procedure through a value cannot know what it does, so it may do nothing that matters.
check_proc_value :: proc(w: ^Walker, p: ^Strict_Proc, node: ^ast.Node) {
	if p == nil {
		no(w, node, "strict mode did not check this procedure, so it cannot be used as a value")
		return
	}
	bad := len(p.summary.events) > 0 || len(p.summary.dead) > 0
	for r, i in p.summary.results {
		bad ||= r.owned || r.borrowed || kind(w, p.results[i].type) != .Plain
	}
	if bad {
		no(w, node, "%s frees, grows, replaces or returns memory, so it can only be called by name", p.name)
	}
}

// The way out that `or_return` takes. The walk goes on without it.
@(private = "file")
leave_with_error :: proc(w: ^Walker, err: Value, node: ^ast.Node) {
	saved := copy_state(w.s)
	events := len(w.events)
	values := make([]Value, len(w.p.results))
	for r, i in w.p.results {
		values[i] = {
			type  = r.type,
			empty = true,
			at    = events,
		}
		if r.entity >= 0 && i + 1 < len(values) {
			values[i] = named_result(w, r, node)
		}
	}
	if len(values) > 0 {
		values[len(values) - 1] = err
	}
	leave_proc(w, values, node)
	w.s = saved
	resize(&w.events, events)
}

@(private = "file")
address_of :: proc(w: ^Walker, n: ^ast.Unary_Expr, want: string) -> Value {
	inner := ast.unparen_expr(n.expr)
	places, type, static := places_of(w, inner)
	if static {
		no(w, n, "a pointer to a `// static` field could be used to store something else there")
	}
	for p in places {
		check_alive(w, p, n, false)
	}
	out := Value {
		type = fmt.aprintf("^%s", type),
		at   = len(w.events),
	}
	roots: [dynamic]Spot
	for p in places {
		if p.var == GLOBAL {
			out.static = true
		} else {
			append(&roots, p)
		}
	}
	out.roots = roots[:]
	return out
}

@(private = "file")
slice_value :: proc(w: ^Walker, n: ^ast.Slice_Expr) -> Value {
	base, base_type, static := places_of(w, n.expr)
	if strings.has_prefix(shape(w, base_type), "^") {
		base, base_type = through_pointer(w, base, base_type, n.expr, static)
		static = false
	}
	held := Value{roots = base, at = len(w.events)}
	value_of(w, n.low)
	value_of(w, n.high)
	still_good(w, held, n.expr)
	t := shape(w, base_type)
	if strings.has_prefix(t, "[^]") {
		no(w, n, "[^]: nothing says how long it is")
		return {type = fmt.aprintf("[]%s", element_type(t)), static = true, at = len(w.events)}
	}
	out := Value {
		type = t if t == "string" || strings.has_prefix(t, "[]") else fmt.aprintf("[]%s", element_type(t)),
		at   = len(w.events),
	}
	target := base
	if t == "string" || t == "untyped string" || strings.has_prefix(t, "[]") || strings.has_prefix(t, "[dynamic]") {
		target = target_of(w, base, base_type, static, n.expr)
	} else if strings.has_prefix(t, "[") {
		for p in base {
			check_alive(w, p, n, true)
		}
	} else {
		no(w, n, "strict mode does not know what this slice gives")
	}
	if t == "untyped string" {
		out.type = "string"
	}
	roots: [dynamic]Spot
	for p in target {
		if p.var == GLOBAL {
			out.static = true
		} else {
			append(&roots, p)
		}
	}
	out.roots = roots[:]
	return out
}

@(private = "file")
binary_value :: proc(w: ^Walker, n: ^ast.Binary_Expr, want: string) -> Value {
	#partial switch n.op.kind {
	case .Cmp_And, .Cmp_Or:
		value_of(w, n.left)
		without := copy_state(w.s)
		value_of(w, n.right)
		w.s = join_state(w, without, w.s)
		return plain("bool")
	case .Cmp_Eq, .Not_Eq:
		left := value_of(w, n.left)
		value_of(w, n.right, left.type) // so that `x == {}` knows what {} is
		return plain("bool")
	case .Lt, .Gt, .Lt_Eq, .Gt_Eq, .In, .Not_In:
		value_of(w, n.left)
		value_of(w, n.right)
		return plain("bool")
	case .Range_Half, .Range_Full:
		value_of(w, n.left)
		value_of(w, n.right)
		return plain("int")
	}
	a := value_of(w, n.left, want)
	b := value_of(w, n.right, want)
	if a.static && b.static {
		return a // literals joined by the compiler
	}
	if kind(w, a.type) != .Plain || kind(w, b.type) != .Plain {
		no(w, n, "strict mode does not know this on a %s", a.type)
	}
	scalar :: proc(type: string) -> bool {
		return type == "" || strings.has_prefix(type, "untyped")
	}
	if scalar(a.type) || strings.has_prefix(shape(w, b.type), "[") || strings.has_prefix(shape(w, b.type), "matrix[") && !strings.has_prefix(shape(w, a.type), "[") {
		return plain(b.type)
	}
	return plain(a.type)
}

// The type of the field or element that part `i` of a literal sets.
@(private = "file")
part_type :: proc(w: ^Walker, type: string, i: int, field: ^ast.Expr) -> (part: string, static: bool) {
	t := shape(w, type)
	if strings.has_prefix(t, "[") || strings.has_prefix(t, "map[") {
		return element_type(t), false
	}
	differs: bool
	for fields in w.types.structs[base_name(type)] {
		for f, k in fields {
			if field != nil ? text_of(w.c, field) == f.name : k == i {
				differs ||= part != "" && (part != f.type || static != f.static)
				part = f.type
				static = f.static
			}
		}
	}
	if differs {
		part, static = "", false // types of the same name, in other scopes or packages
	}
	if field != nil {
		if exact := entity_type(w.c, entity_at(w.c, field.pos.offset)); exact != "" {
			part = exact
			static = w.types.static[entity_at(w.c, field.pos.offset)]
		}
	}
	return
}

@(private = "file")
literal_value :: proc(w: ^Walker, n: ^ast.Comp_Lit, want: string) -> Value {
	type := want if n.type == nil else written_type(w.c, n.type)
	k := kind(w, type)
	t := shape(w, type)
	if strings.has_prefix(type, "[?]") {
		type = fmt.aprintf("[%d]%s", len(n.elems), type[3:])
	}
	if k == .Unknown || k == .Raw {
		no(w, n, "strict mode cannot follow a literal of type %s", type == "" ? "it does not know" : type)
	}
	at := len(w.events)
	parts: [dynamic]Value
	owns := strings.has_prefix(t, "[dynamic]") || strings.has_prefix(t, "map[")
	is_slice := strings.has_prefix(t, "[]")
	for elem, i in n.elems {
		value := elem
		field: ^ast.Expr
		if pair, is_pair := elem.derived.(^ast.Field_Value); is_pair {
			value, field = pair.value, pair.field
			if strings.has_prefix(t, "[") {
				value_of(w, field)
				field = nil
			} else if strings.has_prefix(t, "map[") {
				take(w, value_of(w, field), field, "stored elsewhere")
				field = nil
			}
		}
		wanted, static := part_type(w, type, i, field)
		v := value_of(w, value, wanted)
		if wanted != "" {
			if kind(w, wanted) == .Plain {
				continue
			}
			v.type = wanted
		}
		if kind(w, v.type) == .Plain {
			continue
		}
		if static {
			if !v.static && !v.empty {
				no(w, value, "this field is marked `// static`, and this is not a literal")
			}
			continue
		}
		if owns {
			take(w, v, value, "stored elsewhere")
			continue
		}
		append(&parts, v)
	}
	if owns {
		return {type = type, fresh = len(n.elems) > 0, empty = len(n.elems) == 0, at = at}
	}
	out := Value {
		type  = type,
		empty = len(parts) == 0,
		parts = parts[:],
		at    = at,
	}
	for part in parts {
		out.roots = union_places(out.roots, part.roots)
	}
	if !is_slice || len(n.elems) == 0 {
		return out
	}
	// The elements of a slice literal are on the stack.
	id := node_var(w, n, true)
	declare(w, id)
	if len(parts) > 0 {
		var := &w.s.vars[id]
		var.owned = false
		for r in out.roots {
			var.roots[r] = true
		}
	}
	held := make([]Spot, 1)
	held[0] = {id, ""}
	return {type = type, roots = held, at = len(w.events)}
}

cast_value :: proc(w: ^Walker, v: Value, to: string, node: ^ast.Node, bits: bool) -> Value {
	from_kind, to_kind := kind(w, v.type), kind(w, to)
	if v.empty {
		return {type = to, empty = true, at = v.at}
	}
	if from_kind == .Plain && to_kind == .Plain {
		return plain(to)
	}
	is_text :: proc(t: string) -> bool {
		return t == "string" || t == "[]u8" || t == "[]byte" || t == "untyped string"
	}
	a, b := shape(w, v.type), shape(w, to)
	out := v
	out.type = to
	if a == b || is_text(a) && is_text(b) {
		return out
	}
	if a == "string" && b == "cstring" && v.static {
		return out
	}
	no(w, node, "a %s made into a %s: strict mode cannot follow that", v.type, to == "" ? "type it does not know" : to)
	return out
}
