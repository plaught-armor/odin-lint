package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"

/*
Calls. What Odin itself brings is known here. A procedure of the checked package is run in place of the call, or, if it
has a contract, the contract is all that is known of it: it has to be fulfilled here, and what it promises is taken as
given, because it is proved on its own.
*/

MOST_INLINED :: 6

// `count` says how many values are asked for: some calls only tell of a failure when they are asked.
eval_all :: proc(p: ^Prover, e: ^ast.Expr, want: ^PType = nil, count := 1) -> []Val {
	if p.refused != "" || p.state.dead {
		return {}
	}
	#partial switch n in e.derived {
	case ^ast.Paren_Expr:
		return eval_all(p, n.expr, want, count)
	case ^ast.Call_Expr:
		return p.spec ? one(spec_call(p, n, want)) : call_vals(p, n, want, count)
	case ^ast.Or_Return_Expr:
		vals, good := checked_vals(p, n.expr, e)
		if good != "" {
			before := copy_pstate(p.state)
			narrow(p, negated(good))
			return_failure(p, vals[len(vals) - 1], e)
			p.state = before
			narrow(p, good)
			return vals[:len(vals) - 1]
		}
		return {}
	case ^ast.Or_Branch_Expr:
		vals, good := checked_vals(p, n.expr, e)
		if good != "" {
			before := copy_pstate(p.state)
			narrow(p, negated(good))
			label := ""
			if n.label != nil {
				label = n.label.derived.(^ast.Ident).name
			}
			leave_loop(p, n.token.kind == .Or_Continue, label, e)
			p.state = before
			narrow(p, good)
			return vals[:len(vals) - 1]
		}
		return {}
	}
	return one(val_of(p, e, want))
}

one :: proc(v: Val) -> []Val {
	vals := make([]Val, 1)
	vals[0] = v
	return vals
}

// The values of a call whose last one says whether it went well, and the condition that it did.
@(private = "file")
checked_vals :: proc(p: ^Prover, e, node: ^ast.Expr) -> (vals: []Val, good: string) {
	vals = eval_all(p, e, nil, 2)
	if p.refused != "" || p.state.dead {
		return vals, ""
	}
	if len(vals) == 0 {
		refuse_proof(p, node, "the prover does not understand `%s`", short_text(p, node))
		return
	}
	last := vals[len(vals) - 1]
	#partial switch last.type.kind {
	case .Unknown:
		return vals, fmt.aprintf("(= %s %s)", last.term, zero_of(last.type) or_else "")
	case .Bool:
		return vals, last.term
	case .Enum:
		return vals, fmt.aprintf("(= %s 0)", last.term)
	}
	refuse_proof(p, node, "the prover does not know when `%s` went well", short_text(p, e))
	return
}

or_else_val :: proc(p: ^Prover, n: ^ast.Or_Else_Expr, want: ^PType) -> Val {
	vals, good := checked_vals(p, n.x, n)
	if good == "" || len(vals) != 2 {
		return refuse_proof(p, n, "the prover does not understand `%s`", short_text(p, n))
	}
	type := vals[0].type
	other := convert(p, eval_if(p, negated(good), n.y, type), type, n.y)
	return {term = name_term(p, type.sort, fmt.aprintf("(ite %s %s %s)", good, vals[0].term, other.term)), type = type}
}

calls_something :: proc(e: ^ast.Expr) -> bool {
	found := false
	visit := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node == nil {
				return nil
			}
			#partial switch _ in node.derived {
			case ^ast.Call_Expr, ^ast.Or_Return_Expr, ^ast.Or_Branch_Expr:
				(^bool)(v.data)^ = true
			}
			return v
		},
		data = &found,
	}
	ast.walk(&visit, e)
	return found
}

@(private = "file")
call_vals :: proc(p: ^Prover, call: ^ast.Call_Expr, want: ^PType, count: int) -> []Val {
	if is_cast(p.c, call) {
		type := type_from(p, call.expr)
		return one(cast_val(p, val_of(p, call.args[0], type), type, call))
	}
	if name, known := intrinsic_name(p.all, p.c, call); known {
		return intrinsic_vals(p, call, name, want)
	}
	if u, unseen := unseen_call(p.all, p.c, call); unseen {
		return u.library && is_harmless(u.callee) ? outside_vals(p, call, u.callee) : unseen_vals(p, u, call)
	}
	callee, ok := callee_of(p.c, call)
	if !ok {
		return one(refuse_proof(p, call, "the prover does not know what `%s` calls", short_text(p, call)))
	}
	if entity(p.c, callee.entity).kind == .Builtin {
		return one(builtin_val(p, call, callee.called, want))
	}
	if callee.pkg == "runtime" {
		return runtime_vals(p, call, callee.called, want, count)
	}
	if info, known := p.all.procs[callee.entity]; known {
		args, loans, given := arguments(p, info, call)
		if !given {
			return {}
		}
		vals := info.marked ? call_by_contract(p, info, args, call) : run_inline(p, info, args, call)
		take_back(p, info, loans)
		return vals
	}
	return one(refuse_proof(p, call, "the prover does not know what `%s` calls", short_text(p, call)))
}

// Code of another package. It is taken at its word: `fmt` and `log` change nothing, `math` computes what it says.
@(private = "file")
outside_vals :: proc(p: ^Prover, call: ^ast.Call_Expr, callee: Callee) -> []Val {
	args: [dynamic]Val
	results := results_of(callee.type)
	for arg in call.args {
		type := callee.pkg == "math" && len(results) == 1 && !strings.contains(results[0], "$") ? ptype_of(p.types, results[0]) : nil
		if callee.pkg == "math" || calls_something(arg) || !is_text(arg) {
			append(&args, val_of(p, arg, type))
		}
	}
	if p.refused != "" {
		return {}
	}
	p.trusts[fmt.aprintf("%s.%s", callee.pkg, callee.called)] = true
	vals: [dynamic]Val
	for result in results {
		type := ptype_of(p.types, result)
		if strings.contains(result, "$") {
			if type = bound_type(p, callee.type, result, args[:]); type == nil {
				return one(refuse_proof(p, call, "the prover does not know the type of `%s`", short_text(p, call)))
			}
		}
		append(&vals, unknown_val(p, type, callee.called))
	}
	if callee.pkg == "math" && len(args) == 1 && len(vals) == 1 && vals[0].type.kind == .Float {
		mode := ""
		switch callee.called {
		case "sqrt":
			mode = "fp.sqrt RNE"
		case "floor":
			mode = "fp.roundToIntegral RTN"
		case "ceil":
			mode = "fp.roundToIntegral RTP"
		case "trunc":
			mode = "fp.roundToIntegral RTZ"
		}
		if mode != "" {
			arg := convert(p, args[0], vals[0].type, call)
			whole := fmt.aprintf("(%s %s)", mode, arg.term)
			// Equal as numbers. Which NaN or zero comes out is left open.
			fact(p, fmt.aprintf("(ite (fp.isNaN %s) (fp.isNaN %s) (fp.eq %s %s))", whole, vals[0].term, vals[0].term, whole))
		}
	}
	return vals[:]
}

// What `result` is in this call of a generic procedure: "$T" where a parameter is "$T" or "$T/[$N]$E", or its "$E".
bound_type :: proc(p: ^Prover, called: string, result: string, args: []Val) -> ^PType {
	open := strings.index_byte(called, '(')
	close := strings.index(called, ") ->")
	if open < 0 || close < open {
		return nil
	}
	for param, i in split_top(called[open + 1:close]) {
		if i >= len(args) || args[i].type == nil || strings.has_prefix(args[i].type.name, "untyped") {
			continue
		}
		type := args[i].type
		name := param
		if slash := strings.index_byte(param, '/'); slash >= 0 {
			name = param[:slash]
			if strings.has_suffix(param[slash:], fmt.tprintf("]%s", result)) && (type.kind == .Array || type.kind == .Slice) {
				return type.elem
			}
		}
		if name == result {
			return type
		}
	}
	return nil
}

@(private = "file")
is_text :: proc(e: ^ast.Expr) -> bool {
	lit, ok := e.derived.(^ast.Basic_Lit)
	return ok && lit.tok.kind == .String
}

@(private = "file")
builtin_val :: proc(p: ^Prover, call: ^ast.Call_Expr, name: string, want: ^PType) -> Val {
	switch name {
	case "len", "cap":
		return length_val(p, call, name)
	case "min", "max":
		if len(call.args) == 1 {
			return limit_val(p, call, name)
		}
		v := val_of(p, call.args[0], want)
		for arg in call.args[1:] {
			v = lesser(p, v, val_of(p, arg, want), name, call)
		}
		return v
	case "card":
		return card_val(p, call)
	case "abs":
		return absolute(p, val_of(p, call.args[0], want), call)
	case "clamp":
		return clamped(p, call, want)
	case "size_of", "align_of":
		v := unknown_val(p, ptype_of(p.types, "int"), name)
		fact(p, fmt.aprintf("(<= 0 %s)", v.term))
		return v
	case "unreachable":
		cannot_get_here(p, call)
		return {term = "0", type = ptype_of(p.types, "int")}
	}
	return refuse_proof(p, call, "the prover does not know `%s`", name)
}

@(private = "file")
cannot_get_here :: proc(p: ^Prover, call: ^ast.Call_Expr) {
	must(p, "false", call, "`%s` can be reached", short_text(p, call))
	p.state.dead = true
}

@(private = "file")
length_val :: proc(p: ^Prover, call: ^ast.Call_Expr, name: string) -> Val {
	int_type := ptype_of(p.types, p.spec ? "untyped integer" : "int")
	base := pplace_of(p, call.args[0])
	type := base.type
	if type != nil && type.kind == .Pointer {
		type = type.elem
		if type.kind == .Slice {
			base = pointed(p, read_place(p, base, call), call.args[0])
		}
	}
	if type != nil && type.kind == .Array {
		return int_val(i128(type.count), int_type)
	}
	if type == nil || type.kind != .Slice {
		return refuse_proof(p, call, "the prover does not know the length of `%s`", short_text(p, call.args[0]))
	}
	s := name_term(p, "Slice", read_place(p, base, call).term, "slice")
	length := Val{term = fmt.aprintf("(s_len %s)", s), type = int_type}
	if name == "len" {
		return length
	}
	room := unknown_val(p, int_type, "cap")
	fact(p, fmt.aprintf("(<= %s %s)", length.term, room.term))
	return room
}

// `max(i32)`.
@(private = "file")
limit_val :: proc(p: ^Prover, call: ^ast.Call_Expr, name: string) -> Val {
	type := type_from(p, call.args[0])
	if type != nil && type.kind == .Float {
		most := type.bits == 16 ? 65504 : type.bits == 32 ? f64(max(f32)) : max(f64)
		return {term = float_term(type, name == "min" ? -most : most), type = type}
	}
	if type == nil || type.kind != .Int {
		return refuse_proof(p, call, "the prover does not know `%s`", short_text(p, call))
	}
	bits := type.signed ? type.bits - 1 : type.bits
	if bits > 126 {
		lo, hi := int_limits(type)
		return {term = name == "min" ? lo : hi, type = type}
	}
	if name == "max" {
		return int_val(i128(1) << bits - 1, type)
	}
	return int_val(type.signed ? -(i128(1) << bits) : 0, type)
}

@(private = "file")
lesser :: proc(p: ^Prover, a, b: Val, name: string, node: ^ast.Node) -> Val {
	x, y := same_type(p, a, b, node)
	if p.refused != "" {
		return x
	}
	if x.whole && y.whole {
		return (x.value < y.value) == (name == "min") ? x : y
	}
	if x.type.kind == .Float {
		r := unknown_val(p, x.type, name)
		pick := fmt.aprintf("(ite (%s %s %s) %s %s)", name == "min" ? "fp.lt" : "fp.gt", x.term, y.term, x.term, y.term)
		fact(p, fmt.aprintf("(=> (not (or (fp.isNaN %s) (fp.isNaN %s))) (fp.eq %s %s))", x.term, y.term, r.term, pick))
		return r
	}
	if !is_whole_type(x.type) {
		return refuse_proof(p, node, "the prover does not know `%s` of `%s`", name, x.type.name)
	}
	term := fmt.aprintf("(ite (%s %s %s) %s %s)", name == "min" ? "<=" : ">=", x.term, y.term, x.term, y.term)
	return {term = name_term(p, "Int", term, name), type = x.type}
}

@(private = "file")
absolute :: proc(p: ^Prover, v: Val, node: ^ast.Node) -> Val {
	switch {
	case p.refused != "":
		return v
	case v.whole:
		return int_val(abs(v.value), v.type)
	case is_whole_type(v.type):
		return in_range(p, {term = fmt.aprintf("(ite (< %s 0) (- %s) %s)", v.term, v.term, v.term), type = v.type}, node, "abs")
	case v.type.kind == .Float:
		r := unknown_val(p, v.type, "abs")
		fact(p, fmt.aprintf("(ite (fp.isNaN %s) (fp.isNaN %s) (fp.eq %s (fp.abs %s)))", v.term, r.term, r.term, v.term))
		return r
	}
	return refuse_proof(p, node, "the prover does not know `abs` of `%s`", v.type.name)
}

@(private = "file")
clamped :: proc(p: ^Prover, call: ^ast.Call_Expr, want: ^PType) -> Val {
	v, low := same_type(p, val_of(p, call.args[0], want), val_of(p, call.args[1], want), call)
	high: Val
	v, high = same_type(p, v, val_of(p, call.args[2], want), call)
	if p.refused != "" {
		return v
	}
	low = convert(p, low, v.type, call)
	less := "<"
	equal := "="
	odd := "false"
	if v.type.kind == .Float {
		less, equal = "fp.lt", "fp.eq"
		odd = fmt.aprintf("(or (fp.isNaN %s) (fp.isNaN %s) (fp.isNaN %s))", v.term, low.term, high.term)
	} else if !is_whole_type(v.type) {
		return refuse_proof(p, call, "the prover does not know `clamp` of `%s`", v.type.name)
	}
	r := unknown_val(p, v.type, "clamp")
	inside := fmt.aprintf(
		"(ite (%s %s %s) %s (ite (%s %s %s) %s %s))",
		less, v.term, low.term, low.term, less, high.term, v.term, high.term, v.term,
	)
	either := fmt.aprintf("(or (%s %s %s) (%s %s %s))", equal, r.term, low.term, equal, r.term, high.term)
	fact(p, fmt.aprintf("(or %s (ite (%s %s %s) %s (%s %s %s)))", odd, less, high.term, low.term, either, equal, r.term, inside))
	return r
}

runtime_vals :: proc(p: ^Prover, call: ^ast.Call_Expr, name: string, want: ^PType, count: int) -> []Val {
	if count > 1 && (name == "append" || name == "make" || name == "new") {
		return allocation_vals(p, call, name)
	}
	switch name {
	case "append":
		return one(append_val(p, call))
	case "clear", "pop":
		return shrink(p, call, name)
	case "make":
		return one(make_val(p, call))
	case "new":
		return one(new_val(p, call))
	case "copy":
		return one(copy_val(p, call))
	case "card":
		return one(card_val(p, call))
	case "delete", "free":
		val_of(p, call.args[0])
		return {}
	case "assert", "ensure", "assertf", "ensuref":
		cond := val_of(p, call.args[0])
		if p.refused == "" && !p.state.dead {
			if len(p.inlined) == 0 && p.info.leading[call] {
				fact(p, cond.term) // the caller sees to it
			} else {
				must(p, cond.term, call, "`%s` can fail", short_text(p, call))
			}
		}
		return {}
	case "panic", "panicf", "unimplemented":
		cannot_get_here(p, call)
		return {}
	}
	return one(refuse_proof(p, call, "the prover does not know `%s`", name))
}

// The dynamic array that `&x` or a pointer leads to.
@(private = "file")
growing_place :: proc(p: ^Prover, arg: ^ast.Expr) -> (place: PPlace, ok: bool) {
	if unary, is := ast.unparen_expr(arg).derived.(^ast.Unary_Expr); is && unary.op.kind == .And {
		place = pplace_of(p, unary.expr)
	} else if part, named := named_place(p, arg); named {
		place = part
	} else {
		v := val_of(p, arg)
		if v.type == nil || v.type.kind != .Pointer {
			refuse_proof(p, arg, "the prover does not understand `%s`", short_text(p, arg))
			return
		}
		place = pointed(p, v, arg)
	}
	if p.refused != "" || p.state.dead {
		return
	}
	if place.type.kind != .Slice || !place.type.dynamic_array {
		refuse_proof(p, arg, "the prover does not know this for `%s`", place.type.name)
		return
	}
	return place, true
}

@(private = "file")
append_val :: proc(p: ^Prover, call: ^ast.Call_Expr) -> Val {
	count_type := ptype_of(p.types, "int")
	place, ok := growing_place(p, call.args[0])
	if !ok {
		return {term = "0", type = count_type}
	}
	elem := place.type.elem
	added: [dynamic]Val
	for arg in call.args[1:] {
		if _, named := arg.derived.(^ast.Field_Value); named {
			return refuse_proof(p, arg, "the prover does not know `append` with `%s`", short_text(p, arg))
		}
		v := val_of(p, arg, elem)
		append(&added, call.ellipsis.pos.line > 0 ? v : convert(p, v, elem, arg))
	}
	if p.refused != "" || p.state.dead {
		return {term = "0", type = count_type}
	}
	// Read only now: the arguments may have changed it.
	s := name_term(p, "Slice", read_place(p, place, call).term, "slice")
	row := fmt.aprintf("(select %s (s_obj %s))", heap_of(p, elem), s)
	count := fmt.aprint(len(added))
	if call.ellipsis.pos.line > 0 {
		from := added[0]
		if from.type.kind != .Slice || from.type.elem != elem {
			return refuse_proof(p, call, "the prover does not know what `%s` appends", short_text(p, call))
		}
		count = fmt.aprintf("(s_len %s)", from.term)
		row = moved_row(p, elem, row, fmt.aprintf("(s_len %s)", s), from, count)
	} else {
		for v, i in added {
			row = fmt.aprintf("(store %s (+ (s_len %s) %d) %s)", row, s, i, v.term)
		}
	}
	// It may have room, or move all it has to a new object.
	moved := unknown_term(p, "Bool", "moved")
	fact(p, fmt.aprintf("(=> (= (s_obj %s) 0) %s)", s, moved))
	object := name_term(p, "Int", fmt.aprintf("(ite %s %s (s_obj %s))", moved, new_object(p), s), "object")
	set_heap(p, elem, fmt.aprintf("(store %s %s %s)", heap_of(p, elem), object, row))
	n := Val{term = fmt.aprintf("(slice %s 0 (+ (s_len %s) %s))", object, s, count), type = place.type}
	n.term = name_term(p, "Slice", n.term, "slice")
	write_place(p, place, n, call)
	settled(p, n)
	return {term = count, type = count_type}
}

// The row with `count` elements from the start of the slice put at `at`.
@(private = "file")
moved_row :: proc(p: ^Prover, elem: ^PType, row, at: string, from: Val, count: string) -> string {
	sort := fmt.aprintf("(Array Int %s)", elem.sort)
	old := name_term(p, sort, row, "row")
	source := name_term(p, sort, fmt.aprintf("(select %s (s_obj %s))", heap_of(p, elem), from.term), "row")
	start := from.type.dynamic_array ? "0" : fmt.aprintf("(s_off %s)", from.term)
	n := unknown_term(p, sort, "row")
	write(
		p,
		"(assert (forall ((i Int)) (! (= (select %s i) (ite (and (<= %s i) (< i (+ %s %s))) (select %s (+ %s (- i %s))) (select %s i))) :pattern ((select %s i)))))",
		n, at, at, count, source, start, at, old, n,
	)
	return n
}

@(private = "file")
copy_val :: proc(p: ^Prover, call: ^ast.Call_Expr) -> Val {
	ends: [2]Val
	loans: [2]Loan
	for arg, i in call.args[:2] {
		is_cut: bool
		if loans[i], is_cut = cut_loan(p, arg, nil); !is_cut {
			ends[i] = val_of(p, arg)
		}
	}
	if p.refused != "" || p.state.dead {
		return ends[0]
	}
	for &loan, i in loans {
		if loan.node != nil {
			ends[i] = lend_cut(p, &loan)
		}
	}
	to, from := ends[0], ends[1]
	if to.type.kind != .Slice || from.type.kind != .Slice || to.type.elem != from.type.elem || to.type.dynamic_array {
		return refuse_proof(p, call, "the prover does not know `%s`", short_text(p, call))
	}
	count := fmt.aprintf("(ite (<= (s_len %s) (s_len %s)) (s_len %s) (s_len %s))", to.term, from.term, to.term, from.term)
	count = name_term(p, "Int", count, "copied")
	elem := to.type.elem
	row := fmt.aprintf("(select %s (s_obj %s))", heap_of(p, elem), to.term)
	n := moved_row(p, elem, row, fmt.aprintf("(s_off %s)", to.term), from, count)
	set_heap(p, elem, fmt.aprintf("(store %s (s_obj %s) %s)", heap_of(p, elem), to.term, n))
	if part := loans[0]; part.node != nil {
		write_place(p, part.place, read_place(p, part.copy, part.node), part.node)
	}
	return {term = count, type = ptype_of(p.types, "int")}
}

@(private = "file")
shrink :: proc(p: ^Prover, call: ^ast.Call_Expr, name: string) -> []Val {
	place, ok := growing_place(p, call.args[0])
	if !ok {
		return {}
	}
	s := name_term(p, "Slice", read_place(p, place, call).term, "slice")
	if name == "clear" {
		write_place(p, place, {term = fmt.aprintf("(slice (s_obj %s) 0 0)", s), type = place.type}, call)
		return {}
	}
	must(p, fmt.aprintf("(< 0 (s_len %s))", s), call, "`%s` can be empty here", short_text(p, call.args[0]))
	elem := place.type.elem
	at := fmt.aprintf("(- (s_len %s) 1)", s)
	last := Val{term = fmt.aprintf("(select (select %s (s_obj %s)) %s)", heap_of(p, elem), s, at), type = elem}
	last.term = name_term(p, elem.sort, last.term, "popped")
	write_place(p, place, {term = fmt.aprintf("(slice (s_obj %s) 0 %s)", s, at), type = place.type}, call)
	return one(settled(p, last))
}

@(private = "file")
make_val :: proc(p: ^Prover, call: ^ast.Call_Expr) -> Val {
	type := type_from(p, call.args[0])
	if type == nil || type.kind != .Slice {
		return refuse_proof(p, call, "the prover does not know `%s`", short_text(p, call))
	}
	length := "0"
	for arg, i in call.args[1:] {
		if _, named := arg.derived.(^ast.Field_Value); named || is_allocator(p.c, arg) {
			continue
		}
		v := val_of(p, arg, ptype_of(p.types, "int"))
		if v.type == nil || !is_whole_type(v.type) {
			break
		}
		must(p, fmt.aprintf("(<= 0 %s)", v.term), arg, "`%s` can be negative", short_text(p, arg))
		if i == 0 {
			length = v.term
		} else {
			must(p, fmt.aprintf("(<= %s %s)", length, v.term), arg, "the capacity `%s` can be less than the length", short_text(p, arg))
		}
	}
	zero, ok := zero_of(type.elem)
	if !ok {
		return refuse_proof(p, call, "the prover does not know what an empty `%s` is", type.elem.name)
	}
	object := new_object(p)
	row := fmt.aprintf("((as const (Array Int %s)) %s)", type.elem.sort, zero)
	set_heap(p, type.elem, fmt.aprintf("(store %s %s %s)", heap_of(p, type.elem), object, row))
	return settled(p, {term = name_term(p, "Slice", fmt.aprintf("(slice %s 0 %s)", object, length), "made"), type = type})
}

@(private = "file")
new_val :: proc(p: ^Prover, call: ^ast.Call_Expr) -> Val {
	elem := type_from(p, call.args[0])
	zero, ok := zero_of(elem)
	if elem == nil || !ok {
		return refuse_proof(p, call, "the prover does not know `%s`", short_text(p, call))
	}
	object := new_object(p)
	heap := heap_of(p, elem)
	set_heap(p, elem, fmt.aprintf("(store %s %s (store (select %s %s) 0 %s))", heap, object, heap, object, zero))
	return {term = fmt.aprintf("(ptr %s 0)", object), type = ptype_of(p.types, fmt.aprintf("^%s", elem.name))}
}

// The values of the parameters, those left out included.
@(private = "file")
arguments :: proc(p: ^Prover, info: ^PProc, call: ^ast.Call_Expr) -> (vals: []Val, loans: []Loan, ok: bool) {
	if info.refused != "" {
		refuse_proof(p, call, "`%s` %s", info.name, info.refused)
		return
	}
	if len(call.args) == 1 && len(info.params) > 1 && calls_something(call.args[0]) && info.params[1].default == nil {
		refuse_proof(p, call, "the results of a call are passed on as several arguments")
		return
	}
	vals = make([]Val, len(info.params))
	parts: [dynamic]Loan
	for param, i in info.params {
		if param.variadic && !is_spread(call) {
			vals[i] = gathered(p, call.args[min(i, len(call.args)):], param.type, call)
			continue
		}
		if arg := argument_of(info, call, i); arg != nil {
			place, is_name := named_place(p, arg)
			if whole := addressed(arg); whole != nil || is_name {
				place = is_name ? place : pplace_of(p, whole)
				if is_part(place, param.type) {
					append(&parts, Loan{place = place, param = i, node = arg})
				} else {
					vals[i] = convert(p, address_val(p, place, arg), param.type, arg)
				}
				continue
			}
			if loan, is_cut := cut_loan(p, arg, param.type); is_cut {
				loan.param = i
				append(&parts, loan)
				continue
			}
			vals[i] = convert(p, val_of(p, arg, param.type), param.type, arg)
			continue
		}
		c := p.c
		p.c = info.c
		vals[i] = convert(p, val_of(p, param.default, param.type), param.type, call)
		p.c = c
	}
	if p.refused == "" && !p.state.dead {
		lend_all(p, info, parts[:], vals, call)
	}
	return vals, parts[:], p.refused == "" && !p.state.dead
}

// What is put aside while a procedure is looked at from inside another.
Outer :: struct {
	c:     ^Check,
	names: [dynamic]PName,
	frame: ^PFrame,
	old:   PState,
	spec:  bool,
	pos:   tokenizer.Pos,
}

step_in :: proc(p: ^Prover, c: ^Check) -> Outer {
	outer := Outer{p.c, p.names, p.frame, p.old, p.spec, p.spec_pos}
	p.c = c
	p.names = {}
	return outer
}

step_out :: proc(p: ^Prover, outer: Outer) {
	p.c, p.names, p.frame, p.old, p.spec, p.spec_pos = outer.c, outer.names, outer.frame, outer.old, outer.spec, outer.pos
}

run_inline :: proc(p: ^Prover, info: ^PProc, args: []Val, call: ^ast.Call_Expr) -> []Val {
	for outer in p.inlined {
		if outer.info == info {
			refuse_proof(p, call, "`%s` calls itself, so it needs a contract", info.name)
			return {}
		}
	}
	if len(p.inlined) == MOST_INLINED || info == p.info {
		refuse_proof(p, call, "`%s` needs a contract, the calls go too deep here", info.name)
		return {}
	}
	outer := step_in(p, info.c)
	append(&p.inlined, Inlined{name = info.name, c = outer.c, pos = call.pos, info = info})
	for param, i in info.params {
		p.state.vars[param.entity] = args[i]
		append(&p.names, PName{name = param.name, entity = param.entity})
	}
	p.old = copy_pstate(p.state)
	frame := new_frame(p, info)
	run_body(p, frame)
	vals: [dynamic]Val
	if p.refused == "" {
		p.state = join_pstates(p, frame.returns[:])
		for index in frame.returned {
			append(&vals, p.state.dead ? Val{} : p.state.vars[index])
		}
		for index, i in frame.results {
			delete_key(&p.state.vars, index)
			delete_key(&p.state.vars, frame.returned[i])
		}
	}
	pop(&p.inlined)
	step_out(p, outer)
	return vals[:]
}

call_by_contract :: proc(p: ^Prover, info: ^PProc, args: []Val, call: ^ast.Call_Expr) -> []Val {
	outer := step_in(p, info.c)
	defer step_out(p, outer)
	hidden: map[i32]Val
	for param, i in info.params {
		append(&p.names, PName{name = param.name, entity = -1, val = args[i]})
		if v, ok := p.state.vars[param.entity]; ok {
			hidden[param.entity] = v
		}
		if param.type.kind == .Pointer && !param.may_be_nil {
			p.c = outer.c
			must(
				p, fmt.aprintf("(not (= (p_obj %s) 0))", args[i].term), call,
				"`%s` of `%s` can be nil", param.name, info.name,
			)
			p.c = info.c
		}
	}
	for clause in info.expects {
		require(p, clause, info, outer.c, call)
	}
	p.old = copy_pstate(p.state)
	for param, i in info.params {
		p.state.vars[param.entity] = args[i]
	}
	havoc(p, &info.effects, call)
	for param in info.params {
		delete_key(&p.state.vars, param.entity)
	}
	for index, v in hidden {
		p.state.vars[index] = v
	}
	vals: [dynamic]Val
	for result, i in info.results {
		v := unknown_val(p, result.type, result.name == "" ? "result" : result.name)
		append(&vals, v)
		if result.name != "" {
			append(&p.names, PName{name = result.name, entity = -1, val = v})
		}
		append(&p.names, PName{name = fmt.aprintf("result%d", i), entity = -1, val = v})
		if i == 0 {
			append(&p.names, PName{name = "result", entity = -1, val = v})
		}
	}
	for clause in info.ensures {
		fact(p, clause_term(p, clause))
	}
	return vals[:]
}

@(private = "file")
require :: proc(p: ^Prover, clause: Clause, info: ^PProc, c: ^Check, call: ^ast.Call_Expr) {
	goal := clause_term(p, clause)
	inner := p.c
	p.c = c
	q := question(p, .Contract, call.pos, fmt.aprintf("`%s` needs `%s`%s, which may not hold here", info.name, clause.text, whose(clause)))
	p.c = inner
	ask(p, q, goal)
}

whose :: proc(clause: Clause) -> string {
	return clause.of == "" ? "" : fmt.aprintf(" (the invariant of `%s`)", clause.of)
}

// Whether a clause of a contract holds in this state.
clause_term :: proc(p: ^Prover, clause: Clause) -> string {
	spec, pos := p.spec, p.spec_pos
	c := p.c
	p.spec, p.spec_pos = true, clause.pos
	p.c = clause.c == nil ? c : clause.c
	defer p.spec, p.spec_pos, p.c = spec, pos, c
	return name_term(p, "Bool", spec_term(p, clause.spec), "claim")
}

spec_term :: proc(p: ^Prover, s: ^Spec) -> string {
	switch s.kind {
	case .Expr:
		v := val_of(p, s.expr, ptype_of(p.types, "bool"))
		if p.refused == "" && v.type.kind != .Bool {
			refuse_proof(p, nil, "`%s` is not a condition", s.text)
		}
		return v.term
	case .Implies:
		return fmt.aprintf("(=> %s %s)", spec_term(p, s.a), spec_term(p, s.b))
	case .And:
		return fmt.aprintf("(and %s %s)", spec_term(p, s.a), spec_term(p, s.b))
	case .Or:
		return fmt.aprintf("(or %s %s)", spec_term(p, s.a), spec_term(p, s.b))
	case .Forall, .Exists:
		return quantified(p, s)
	}
	return "true"
}

@(private = "file")
quantified :: proc(p: ^Prover, s: ^Spec) -> string {
	plain := make([]Bound_Use, len(s.names))
	for &use in plain {
		use = {sign = 1, base = "0"}
	}
	uses: [dynamic]Bound_Use
	outer := p.uses
	p.uses = &uses
	first := quantified_over(p, s, plain)
	p.uses = outer
	if outer != nil {
		for use in uses {
			if !slice.contains(s.names, use.name) {
				append(outer, use)
			}
		}
	}
	if p.refused != "" {
		return first
	}
	// The solver finds the case it needs by the memory that is read, so the variable has to be the place in memory itself:
	// not i for s[i], but where s[i] is. Every place that is read with it gives one way to say the same.
	ways := strings.builder_make()
	count := 0
	for use in uses {
		if use.name != s.names[0] || count == MOST_WAYS {
			continue
		}
		over := slice.clone(plain)
		over[0] = use
		for name, i in s.names[1:] {
			for other in uses {
				if other.name == name {
					over[i + 1] = other
					break
				}
			}
		}
		fmt.sbprintf(&ways, " %s", quantified_over(p, s, over))
		count += 1
	}
	switch count {
	case 0:
		return first
	case 1:
		return strings.to_string(ways)[1:]
	}
	return fmt.aprintf("(and%s)", strings.to_string(ways))
}

MOST_WAYS :: 3

// An element whose place is `base + variable`, or `base - variable`.
Bound_Use :: struct {
	name: string,
	sign: int,
	base: string,
}

// Writes the quantifier with variables that stand for `sign * (variable - base)`.
@(private = "file")
quantified_over :: proc(p: ^Prover, s: ^Spec, over: []Bound_Use) -> string {
	low := val_of(p, s.low).term
	high := val_of(p, s.high).term
	named := len(p.names)
	vars, ranges := strings.builder_make(), strings.builder_make()
	for name, i in s.names {
		index := fresh_name(p, name)
		append(&p.bound, index)
		fmt.sbprintf(&vars, "(%s Int)", index)
		if over[i].base != "0" {
			index = over[i].sign > 0 ? fmt.aprintf("(- %s %s)", index, over[i].base) : fmt.aprintf("(- %s %s)", over[i].base, index)
		}
		append(&p.names, PName{name = name, entity = -1, val = math_int(p, index)})
		fmt.sbprintf(&ranges, " (<= %s %s) (%s %s %s)", low, index, s.closed ? "<=" : "<", index, high)
	}
	body := spec_term(p, s.a)
	resize(&p.bound, len(p.bound) - len(s.names))
	resize(&p.names, named)
	if s.kind == .Forall {
		return fmt.aprintf("(forall (%s) (=> (and%s) %s))", strings.to_string(vars), strings.to_string(ranges), body)
	}
	return fmt.aprintf("(exists (%s) (and%s %s))", strings.to_string(vars), strings.to_string(ranges), body)
}

// Notes that an element at `offset + index` is read, if exactly one variable of a quantifier is in the index, once.
note_use :: proc(p: ^Prover, offset: string, index: ^ast.Expr) {
	if p.uses == nil {
		return
	}
	found := Linear{p = p, at = -1}
	if !is_linear(&found, index, 1) || found.at < 0 {
		return
	}
	uses, val := p.uses, p.names[found.at].val
	p.uses = nil
	p.names[found.at].val = math_int(p, "0")
	rest := val_of(p, index).term
	p.names[found.at].val = val
	p.uses = uses
	base := offset == "0" ? rest : fmt.aprintf("(+ %s %s)", offset, rest)
	for name in p.bound {
		if strings.contains(base, name) {
			return
		}
	}
	use := Bound_Use{p.names[found.at].name, found.sign, base}
	for other in uses {
		if other == use {
			return
		}
	}
	append(uses, use)
}

@(private = "file")
Linear :: struct {
	p:    ^Prover,
	at:   int, // of the variable, in `names`
	sign: int,
}

// False if a variable of a quantifier stands in it twice, or under anything but plus and minus.
@(private = "file")
is_linear :: proc(l: ^Linear, e: ^ast.Expr, sign: int) -> bool {
	#partial switch n in ast.unparen_expr(e).derived {
	case ^ast.Ident:
		#reverse for name, i in l.p.names {
			if name.name != n.name {
				continue
			}
			if name.entity != -1 || !slice.contains(l.p.bound[:], name.val.term) {
				return true
			}
			if l.at >= 0 {
				return false
			}
			l.at, l.sign = i, sign
			return true
		}
		return true
	case ^ast.Binary_Expr:
		#partial switch n.op.kind {
		case .Add:
			return is_linear(l, n.left, sign) && is_linear(l, n.right, sign)
		case .Sub:
			return is_linear(l, n.left, sign) && is_linear(l, n.right, -sign)
		}
	}
	inside := Linear{p = l.p, at = -1}
	return !speaks_of_bound(&inside, e)
}

@(private = "file")
speaks_of_bound :: proc(l: ^Linear, e: ^ast.Expr) -> bool {
	visit := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node == nil {
				return nil
			}
			l := (^Linear)(v.data)
			if ident, ok := node.derived.(^ast.Ident); ok {
				for name in l.p.names {
					if name.name == ident.name && slice.contains(l.p.bound[:], name.val.term) {
						l.at = 0
					}
				}
			}
			return v
		},
		data = l,
	}
	ast.walk(&visit, e)
	return l.at >= 0
}

// A call in a contract. The compiler has not seen it, so its name is all there is.
@(private = "file")
spec_call :: proc(p: ^Prover, call: ^ast.Call_Expr, want: ^PType) -> Val {
	if type := type_from(p, call.expr); type != nil && type.kind != .Unknown {
		return cast_val(p, val_of(p, call.args[0], type), type, call)
	}
	ident, ok := call.expr.derived.(^ast.Ident)
	if !ok {
		if name := bit_count_name(call); name != "" {
			return intrinsic_vals(p, call, name, want)[0]
		}
		return refuse_proof(p, call, "a contract can call only procedures of its own package")
	}
	switch ident.name {
	case "len", "min", "max", "abs", "clamp", "card":
		return builtin_val(p, call, ident.name, want)
	case "old":
		now := p.state
		p.state = copy_pstate(p.old)
		p.state.pc, p.state.dead = now.pc, now.dead
		v := val_of(p, call.args[0], want)
		p.state = now
		return v
	case "fresh":
		v := val_of(p, call.args[0])
		part := v.type.kind == .Pointer ? "p_obj" : "s_obj"
		if v.type.kind != .Pointer && v.type.kind != .Slice {
			return refuse_proof(p, call, "`fresh` is about memory")
		}
		return {term = fmt.aprintf("(<= %s (%s %s))", p.old.next, part, v.term), type = ptype_of(p.types, "bool")}
	}
	index, found := contract_name(p, ident.name, .Procedure)
	info := p.all.procs[index] or_else nil
	if !found || info == nil {
		return refuse_proof(p, call, "`%s` in a contract is not known", ident.name)
	}
	return spec_inline(p, info, call)
}

// A procedure that is one `return EXPRESSION` can be used in contracts.
@(private = "file")
spec_inline :: proc(p: ^Prover, info: ^PProc, call: ^ast.Call_Expr) -> Val {
	body := info.lit.body.derived.(^ast.Block_Stmt)
	ret: ^ast.Return_Stmt
	if len(body.stmts) == 1 {
		ret = body.stmts[0].derived.(^ast.Return_Stmt) or_else nil
	}
	if ret == nil || len(ret.results) != 1 || info.refused != "" || len(call.args) != len(info.params) || len(p.inlined) > MOST_INLINED {
		return refuse_proof(p, call, "a contract can call `%s` only if it is a single `return` that does not call itself", info.name)
	}
	args := make([]Val, len(call.args))
	for arg, i in call.args {
		args[i] = convert(p, val_of(p, arg, info.params[i].type), info.params[i].type, call)
	}
	outer := step_in(p, info.c)
	append(&p.inlined, Inlined{name = info.name, c = outer.c, pos = p.spec_pos, info = info})
	for param, i in info.params {
		append(&p.names, PName{name = param.name, entity = -1, val = args[i]})
	}
	v := val_of(p, ret.results[0], info.results[0].type)
	v = convert(p, v, info.results[0].type, call)
	pop(&p.inlined)
	step_out(p, outer)
	return v
}
