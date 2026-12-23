package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"

// Runs statements on the state of the prover.

new_frame :: proc(p: ^Prover, info: ^PProc) -> ^PFrame {
	frame := new(PFrame)
	frame.info = info
	frame.results = make([]i32, len(info.results))
	frame.returned = make([]i32, len(info.results))
	p.frame = frame
	for result, i in info.results {
		index := result.entity
		if index < 0 {
			index = made_up(p)
		}
		frame.results[i] = index
		v: Val
		if result.default != nil {
			v = convert(p, val_of(p, result.default, result.type), result.type, result.default)
		} else if zero, ok := zero_of(result.type); ok {
			v = {term = zero, type = result.type}
		} else {
			v = unknown_val(p, result.type, "result")
		}
		frame.returned[i] = made_up(p)
		start_var(p, index, v, nil)
		if result.name != "" {
			append(&p.names, PName{name = result.name, entity = index})
		}
	}
	return frame
}

// A number for a variable that the program does not have.
made_up :: proc(p: ^Prover) -> i32 {
	p.count += 1
	return -1000 - i32(p.count)
}

run_body :: proc(p: ^Prover, frame: ^PFrame) {
	run_stmt(p, frame.info.lit.body)
	if !p.state.dead {
		finish_return(p, frame.info.lit.body, true)
	}
}

// The procedure ends here, with its results in place. What is deferred sees them, but no longer changes what is returned.
finish_return :: proc(p: ^Prover, node: ^ast.Node, at_end := false) {
	vals := make([]Val, len(p.frame.results))
	for index, i in p.frame.results {
		vals[i] = read_place(p, var_place(p, index), node)
	}
	run_deferred(p, 0)
	if p.state.dead || p.refused != "" {
		return
	}
	for v, i in vals {
		p.state.vars[p.frame.returned[i]] = v
	}
	if len(p.inlined) == 0 {
		check_ensures(p, node, at_end)
	}
	append(&p.frame.returns, p.state)
	p.state = {dead = true, pc = "false", next = p.state.next}
}

@(private = "file")
check_ensures :: proc(p: ^Prover, node: ^ast.Node, at_end: bool) {
	names := p.names
	p.names = contract_names(p)
	for clause in p.info.ensures {
		pos := node.pos
		if at_end {
			pos = node.end
			pos.offset -= 1
			pos.column -= 1
		}
		goal := clause_term(p, clause)
		ask(p, {kind = .Contract, c = p.c, pos = pos, text = unkept_text(clause)}, goal)
	}
	p.names = names
}

@(private = "file")
unkept_text :: proc(clause: Clause) -> string {
	if clause.of != "" {
		return fmt.aprintf("the invariant of `%s`, `%s`, may not hold here", clause.of, clause.text)
	}
	return fmt.aprintf("`ensures: %s` may not hold here", clause.text)
}

// What a contract can name: the parameters and the results. A local variable of the same name does not count.
@(private = "file")
contract_names :: proc(p: ^Prover) -> (names: [dynamic]PName) {
	for param in p.info.params {
		append(&names, PName{name = param.name, entity = param.entity})
	}
	for result, i in p.info.results {
		index := p.frame.returned[i]
		if result.name != "" {
			append(&names, PName{name = result.name, entity = index})
		}
		append(&names, PName{name = fmt.aprintf("result%d", i), entity = index})
		if i == 0 {
			append(&names, PName{name = "result", entity = index})
		}
	}
	return
}

// Runs what was deferred since, last first. The list stays: other paths still need it.
run_deferred :: proc(p: ^Prover, since: int) {
	all := p.frame.defers
	for i := len(all) - 1; i >= since && !p.state.dead && p.refused == ""; i -= 1 {
		p.frame.defers = {}
		run_stmt(p, all[i])
	}
	p.frame.defers = all
}

exec_list :: proc(p: ^Prover, stmts: []^ast.Stmt) {
	names, defers := len(p.names), len(p.frame.defers)
	for stmt in stmts {
		if p.refused != "" {
			return
		}
		if p.state.dead {
			break
		}
		run_stmt(p, stmt)
	}
	run_deferred(p, defers)
	resize(&p.frame.defers, defers)
	resize(&p.names, names)
}

run_stmt :: proc(p: ^Prover, stmt: ^ast.Stmt) {
	if p.refused != "" || p.state.dead || stmt == nil || is_inactive(p.c, stmt) {
		return
	}
	#partial switch n in stmt.derived {
	case ^ast.Empty_Stmt:
	case ^ast.Block_Stmt:
		if n.label != nil {
			exec_breakable(p, n)
		} else {
			exec_list(p, n.stmts)
		}
	case ^ast.Expr_Stmt:
		eval_all(p, n.expr)
	case ^ast.Value_Decl:
		exec_decl(p, n)
	case ^ast.Assign_Stmt:
		exec_assign(p, n)
	case ^ast.Return_Stmt:
		exec_return(p, n)
	case ^ast.Defer_Stmt:
		append(&p.frame.defers, n.stmt)
	case ^ast.If_Stmt:
		exec_if(p, n)
	case ^ast.When_Stmt:
		// The branch that is not taken is inactive.
		run_stmt(p, n.body)
		run_stmt(p, n.else_stmt)
	case ^ast.Switch_Stmt:
		exec_switch(p, n)
	case ^ast.For_Stmt, ^ast.Range_Stmt:
		run_loop(p, stmt)
	case ^ast.Branch_Stmt:
		exec_branch(p, n)
	case:
		refuse_proof(p, stmt, "the prover does not understand `%s`", short_text(p, stmt))
	}
}

@(private = "file")
label_name :: proc(label: ^ast.Expr) -> string {
	if label == nil {
		return ""
	}
	ident, ok := label.derived.(^ast.Ident)
	return ok ? ident.name : ""
}

@(private = "file")
exec_breakable :: proc(p: ^Prover, n: ^ast.Block_Stmt) {
	append(&p.frame.loops, PLoop{label = label_name(n.label), is_block = true, defers = len(p.frame.defers)})
	exec_list(p, n.stmts)
	loop := pop(&p.frame.loops)
	append(&loop.breaks, p.state)
	p.state = join_pstates(p, loop.breaks[:])
}

@(private = "file")
exec_branch :: proc(p: ^Prover, n: ^ast.Branch_Stmt) {
	#partial switch n.tok.kind {
	case .Break, .Continue:
		leave_loop(p, n.tok.kind == .Continue, n.label == nil ? "" : n.label.name, n)
	case .Fallthrough:
		if len(p.frame.defers) > p.frame.loops[len(p.frame.loops) - 1].defers {
			refuse_proof(p, n, "the prover does not know what `fallthrough` does with `defer`")
			return
		}
		p.falls = p.state
		p.state.dead = true
	case:
		refuse_proof(p, n, "the prover does not understand `%s`", short_text(p, n))
	}
}

// `break` and `continue`: the state goes to where they lead.
leave_loop :: proc(p: ^Prover, again: bool, label: string, node: ^ast.Node) {
	#reverse for loop, i in p.frame.loops {
		if label != "" ? loop.label != label : loop.is_block || again && loop.is_switch {
			continue
		}
		run_deferred(p, loop.defers)
		if !p.state.dead {
			target := &p.frame.loops[i]
			append(again ? &target.continues : &target.breaks, copy_pstate(p.state))
		}
		p.state.dead = true
		return
	}
	refuse_proof(p, node, "the prover does not know where `%s` leads", short_text(p, node))
}

@(private = "file")
exec_decl :: proc(p: ^Prover, n: ^ast.Value_Decl) {
	if !n.is_mutable {
		return
	}
	if n.is_using || len(n.attributes) > 0 {
		refuse_proof(p, n, "the prover does not understand `%s`", short_text(p, n))
		return
	}
	vals := decl_vals(p, n)
	if p.refused != "" || p.state.dead {
		return
	}
	for name, i in n.names {
		ident, ok := name.derived.(^ast.Ident)
		if !ok || i >= len(vals) {
			refuse_proof(p, n, "the prover does not understand `%s`", short_text(p, n))
			return
		}
		if ident.name != "_" && entity_at(p.c, ident.pos.offset) not_in p.all.parts {
			declare_var(p, ident, vals[i])
		}
	}
}

@(private = "file")
name_type :: proc(p: ^Prover, name: ^ast.Expr) -> ^PType {
	ident, ok := name.derived.(^ast.Ident)
	return ok && ident.name != "_" ? ptype_of(p.types, entity_type(p.c, entity_at(p.c, ident.pos.offset))) : nil
}

@(private = "file")
decl_vals :: proc(p: ^Prover, n: ^ast.Value_Decl) -> []Val {
	if len(n.values) == 1 && len(n.names) > 1 {
		vals := eval_all(p, n.values[0], nil, len(n.names))
		for &v, i in vals {
			if i < len(n.names) {
				v = convert(p, v, name_type(p, n.names[i]), n)
			}
		}
		return vals
	}
	vals := make([]Val, len(n.names))
	for name, i in n.names {
		type := name_type(p, name)
		if ident, ok := name.derived.(^ast.Ident); ok && name_part(p, ident) {
			continue
		}
		if i < len(n.values) {
			if _, undefined := n.values[i].derived.(^ast.Undef); undefined {
				vals[i] = unknown_val(p, type, "undefined")
			} else {
				vals[i] = convert(p, val_of(p, n.values[i], type), type, n)
			}
			continue
		}
		zero, ok := zero_of(type)
		if !ok {
			refuse_proof(p, n, "the prover does not know what an empty `%s` is", type.name)
			return {}
		}
		vals[i] = {term = zero, type = type}
	}
	return vals
}

// Puts a new variable in place. One whose address is taken gets an object of its own.
declare_var :: proc(p: ^Prover, ident: ^ast.Ident, v: Val) {
	index := entity_at(p.c, ident.pos.offset)
	append(&p.names, PName{name = ident.name, entity = index})
	start_var(p, index, v, ident)
}

@(private = "file")
start_var :: proc(p: ^Prover, index: i32, v: Val, ident: ^ast.Ident) {
	if !p.all.boxed[index] {
		n := v
		if ident != nil && len(v.term) >= 24 && len(p.bound) == 0 {
			n.term = name_term(p, v.type.sort, v.term, ident.name)
		}
		p.state.vars[index] = n
		return
	}
	object := new_object(p)
	p.state.vars[index] = {term = object, type = v.type}
	write_place(p, var_place(p, index), v, ident)
}

@(private = "file")
exec_assign :: proc(p: ^Prover, n: ^ast.Assign_Stmt) {
	if n.op.kind != .Eq {
		exec_op_assign(p, n)
		return
	}
	places := make([]PPlace, len(n.lhs))
	for l, i in n.lhs {
		if ident, ok := l.derived.(^ast.Ident); ok && ident.name == "_" {
			continue
		}
		places[i] = pplace_of(p, l)
	}
	vals: [dynamic]Val
	if len(n.rhs) == 1 && len(n.lhs) > 1 {
		append(&vals, ..eval_all(p, n.rhs[0], nil, len(n.lhs)))
	} else {
		for r, i in n.rhs {
			append(&vals, val_of(p, r, places[i].type))
		}
	}
	if p.refused != "" || p.state.dead {
		return
	}
	if len(vals) < len(n.lhs) {
		refuse_proof(p, n, "the prover does not understand `%s`", short_text(p, n))
		return
	}
	for place, i in places {
		if place.type != nil {
			write_place(p, place, convert(p, vals[i], place.type, n), n)
		}
	}
}

@(private = "file")
exec_op_assign :: proc(p: ^Prover, n: ^ast.Assign_Stmt) {
	op: tokenizer.Token_Kind
	#partial switch n.op.kind {
	case .Add_Eq:
		op = .Add
	case .Sub_Eq:
		op = .Sub
	case .Mul_Eq:
		op = .Mul
	case .Quo_Eq:
		op = .Quo
	case .Mod_Eq:
		op = .Mod
	case .Mod_Mod_Eq:
		op = .Mod_Mod
	case .And_Eq:
		op = .And
	case .Or_Eq:
		op = .Or
	case .Xor_Eq:
		op = .Xor
	case .And_Not_Eq:
		op = .And_Not
	case .Shl_Eq:
		op = .Shl
	case .Shr_Eq:
		op = .Shr
	case .Cmp_And_Eq, .Cmp_Or_Eq:
		exec_bool_assign(p, n)
		return
	case:
		refuse_proof(p, n, "the prover does not understand `%s`", short_text(p, n))
		return
	}
	place := pplace_of(p, n.lhs[0])
	if p.refused != "" || p.state.dead {
		return
	}
	shift := op == .Shl || op == .Shr
	right := val_of(p, n.rhs[0], shift ? nil : place.type)
	v := read_place(p, place, n)
	if p.refused != "" || p.state.dead {
		return
	}
	if shift {
		v = shift_val(p, op, v, right, n)
	} else if is_matrix(v) || is_matrix(right) {
		v = matrix_arith(p, op, v, right, n)
	} else {
		a, b := same_type(p, v, right, n)
		v = arith(p, op, a, b, n)
	}
	write_place(p, place, convert(p, v, place.type, n), n)
}

// `a &&= b` works out `b` only if `a` holds, and `a ||= b` only if it does not.
@(private = "file")
exec_bool_assign :: proc(p: ^Prover, n: ^ast.Assign_Stmt) {
	place := pplace_of(p, n.lhs[0])
	if p.refused != "" || p.state.dead {
		return
	}
	v := read_place(p, place, n)
	ands := n.op.kind == .Cmp_And_Eq
	right := eval_if(p, ands ? v.term : negated(v.term), n.rhs[0], place.type)
	if p.refused != "" || p.state.dead {
		return
	}
	if right.type.kind != .Bool || v.type.kind != .Bool {
		refuse_proof(p, n, "the prover does not understand `%s`", short_text(p, n))
		return
	}
	v.term = name_term(p, "Bool", fmt.aprintf("(%s %s %s)", ands ? "and" : "or", v.term, right.term), "cond")
	write_place(p, place, v, n)
}

@(private = "file")
exec_return :: proc(p: ^Prover, n: ^ast.Return_Stmt) {
	results := p.frame.info.results
	vals: [dynamic]Val
	if len(n.results) == 1 && len(results) > 1 {
		append(&vals, ..eval_all(p, n.results[0], nil, len(results)))
	} else {
		for r, i in n.results {
			append(&vals, convert(p, val_of(p, r, results[i].type), results[i].type, r))
		}
	}
	if p.refused != "" || p.state.dead {
		return
	}
	if len(vals) != 0 && len(vals) != len(results) {
		refuse_proof(p, n, "the prover does not understand `%s`", short_text(p, n))
		return
	}
	for v, i in vals {
		write_place(p, var_place(p, p.frame.results[i]), convert(p, v, results[i].type, n), n)
	}
	finish_return(p, n)
}

// What `or_return` does when it returns.
return_failure :: proc(p: ^Prover, v: Val, node: ^ast.Node) {
	last := len(p.frame.results) - 1
	if last < 0 || p.state.dead {
		return
	}
	write_place(p, var_place(p, p.frame.results[last]), convert(p, v, p.frame.info.results[last].type, node), node)
	finish_return(p, node)
}

@(private = "file")
exec_if :: proc(p: ^Prover, n: ^ast.If_Stmt) {
	names := len(p.names)
	run_stmt(p, n.init)
	cond := val_of(p, n.cond)
	if p.refused != "" || p.state.dead {
		return
	}
	other := copy_pstate(p.state)
	narrow(p, cond.term)
	run_stmt(p, n.body)
	done := p.state
	p.state = other
	narrow(p, negated(cond.term))
	run_stmt(p, n.else_stmt)
	if p.refused == "" {
		p.state = join_pstates(p, {done, p.state})
	}
	resize(&p.names, names)
}

@(private = "file")
exec_switch :: proc(p: ^Prover, n: ^ast.Switch_Stmt) {
	names := len(p.names)
	run_stmt(p, n.init)
	tag: Val
	if n.cond != nil {
		tag = val_of(p, n.cond)
		if p.refused == "" && !p.state.dead {
			tag.term = name_term(p, tag.type.sort, tag.term, "tag")
		}
	}
	clauses := n.body.derived.(^ast.Block_Stmt).stmts
	entries := make([]PState, len(clauses))
	default := -1
	for stmt, i in clauses {
		clause := stmt.derived.(^ast.Case_Clause)
		if len(clause.list) == 0 {
			default = i
			continue
		}
		hit := clause_condition(p, clause, tag, n.cond != nil)
		if p.refused != "" {
			return
		}
		rest := copy_pstate(p.state)
		narrow(p, hit)
		entries[i] = p.state
		p.state = rest
		narrow(p, negated(hit))
	}
	append(&p.frame.loops, PLoop{label = label_name(n.label), is_switch = true, defers = len(p.frame.defers)})
	ends: [dynamic]PState
	if default >= 0 {
		entries[default] = p.state
	} else {
		append(&ends, p.state)
	}
	p.falls.dead = true
	for stmt, i in clauses {
		p.state = p.falls.dead ? entries[i] : join_pstates(p, {entries[i], p.falls})
		p.falls = {dead = true}
		exec_list(p, stmt.derived.(^ast.Case_Clause).body)
		append(&ends, p.state)
	}
	loop := pop(&p.frame.loops)
	append(&ends, ..loop.breaks[:])
	if p.refused == "" {
		p.state = join_pstates(p, ends[:])
	}
	resize(&p.names, names)
}

@(private = "file")
clause_condition :: proc(p: ^Prover, clause: ^ast.Case_Clause, tag: Val, tagged: bool) -> string {
	hit := "false"
	for e in clause.list {
		term: string
		if !tagged {
			term = eval_if(p, negated(hit), e, nil).term
		} else if range, ok := e.derived.(^ast.Binary_Expr); ok && (range.op.kind == .Ellipsis || range.op.kind == .Range_Full || range.op.kind == .Range_Half) {
			a, low := same_type(p, tag, val_of(p, range.left, tag.type), e)
			b, high := same_type(p, tag, val_of(p, range.right, tag.type), e)
			if p.refused != "" {
				return ""
			}
			above := compare_terms(p, .Gt_Eq, a, low, e)
			term = fmt.aprintf("(and %s %s)", above, compare_terms(p, range.op.kind == .Range_Half ? .Lt : .Lt_Eq, b, high, e))
		} else {
			a, b := same_type(p, tag, val_of(p, e, tag.type), e)
			if p.refused != "" {
				return ""
			}
			term = compare_terms(p, .Cmp_Eq, a, b, e)
		}
		hit = hit == "false" ? term : fmt.aprintf("(or %s %s)", hit, term)
	}
	return name_term(p, "Bool", hit, "case")
}
