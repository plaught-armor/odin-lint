package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:strconv"
import "core:strings"

/*
What the compiler itself brings: counting bits, arithmetic that says when it does not fit, memory that other threads
use too, and memory read as another type. Memory that is reached atomically has an unknown value at every read, since
another thread may have written it. The same names in `core:math/bits` and `core:sync` stand for the same things.
*/

// The name of what `call` calls, when it is described here.
intrinsic_name :: proc(all: ^Prove, c: ^Check, call: ^ast.Call_Expr) -> (name: string, ok: bool) {
	callee := callee_of(c, call) or_return
	if callee.entity in all.procs {
		return
	}
	builtin := entity(c, callee.entity).kind == .Builtin
	if !builtin && callee.pkg != "bits" && callee.pkg != "sync" && callee.pkg != "intrinsics" {
		return
	}
	name = callee.called
	switch name {
	case "trailing_zeros":
		name = "count_trailing_zeros"
	case "leading_zeros":
		name = "count_leading_zeros"
	case "overflowing_add", "overflowing_sub", "overflowing_mul":
		name = strings.concatenate({"overflow", name[len("overflowing"):]})
	case "count_ones", "count_zeros", "count_trailing_zeros", "count_leading_zeros", "count_trailing_ones", "count_leading_ones":
	case "reverse_bits", "byte_swap", "saturating_add", "saturating_sub", "overflow_add", "overflow_sub", "overflow_mul":
	case "likely", "unlikely", "expect", "cpu_relax":
	case "volatile_load", "volatile_store", "non_temporal_load", "non_temporal_store", "unaligned_load", "unaligned_store":
	case:
		return name, strings.has_prefix(name, "atomic_") && name != "atomic_type_is_lock_free"
	}
	return name, true
}

// The name of an `intrinsics.count_ones(x)` or the like in a contract, which the compiler has not seen.
bit_count_name :: proc(call: ^ast.Call_Expr) -> string {
	selector, ok := call.expr.derived.(^ast.Selector_Expr)
	if !ok || len(call.args) != 1 {
		return ""
	}
	if pkg, is_name := selector.expr.derived.(^ast.Ident); !is_name || pkg.name != "intrinsics" && pkg.name != "bits" {
		return ""
	}
	switch name := selector.field.name; name {
	case "count_ones", "count_zeros", "count_trailing_zeros", "count_leading_zeros", "reverse_bits", "byte_swap":
		return name
	}
	return ""
}

intrinsic_vals :: proc(p: ^Prover, call: ^ast.Call_Expr, name: string, want: ^PType) -> []Val {
	switch name {
	case "cpu_relax", "atomic_thread_fence", "atomic_signal_fence":
		return {}
	case "unaligned_load", "unaligned_store":
		return unaligned_vals(p, call, name == "unaligned_store")
	case "volatile_load", "volatile_store", "non_temporal_load", "non_temporal_store":
		return shared_vals(p, call, name)
	case "likely", "unlikely":
		return one(val_of(p, call.args[0], want))
	}
	if strings.has_prefix(name, "atomic_") {
		return shared_vals(p, call, name)
	}
	x := val_of(p, call.args[0], want)
	if len(call.args) == 1 {
		return one(counted_bits(p, x, name, call))
	}
	y: Val
	x, y = same_type(p, x, val_of(p, call.args[1], is_untyped(x) ? want : x.type), call)
	if p.refused != "" || p.state.dead || name == "expect" {
		return one(x)
	}
	return checked_sum(p, x, y, name, call)
}

@(private = "file")
counted_bits :: proc(p: ^Prover, given: Val, name: string, node: ^ast.Node) -> Val {
	if p.refused != "" || p.state.dead {
		return given
	}
	if name == "byte_swap" && given.type.kind == .Float {
		return unknown_val(p, given.type, "swapped")
	}
	if given.type.kind != .Int {
		return refuse_proof(p, node, "the prover does not know `%s` of the type `%s`", name, given.type.name)
	}
	if name == "byte_swap" {
		return {term = name_term(p, "Int", swapped_bytes(p, given), "swapped"), type = given.type}
	}
	v := unknown_val(p, given.type, "bits")
	if name == "reverse_bits" {
		fact(p, fmt.aprintf("(= (= %s 0) (= %s 0))", v.term, given.term))
		return v
	}
	n, x := given.type.bits, name_term(p, "Int", given.term, "of")
	fact(p, fmt.aprintf("(<= 0 %s %d)", v.term, n))
	switch name {
	case "count_ones":
		fact(p, fmt.aprintf("(= (= %s 0) (= %s 0))", v.term, x))
		fact(p, fmt.aprintf("(=> (< 0 %s) (<= %s %s))", x, v.term, x))
	case "count_zeros":
		fact(p, fmt.aprintf("(= (= %s %d) (= %s 0))", v.term, n, x))
	case "count_trailing_zeros":
		fact(p, fmt.aprintf("(= (= %s %d) (= %s 0))", v.term, n, x))
		fact(p, fmt.aprintf("(=> (< 0 %s) (and (<= (pow2_%d %s) %s) (bit %s %s)))", x, n, v.term, x, x, v.term))
		fact(p, fmt.aprintf("(=> (not (= %s 0)) (= (mod (div %s (pow2_%d %s)) 2) 1))", x, x, n, v.term))
		fact(p, fmt.aprintf("(= (= %s 0) (= (mod %s 2) 1))", v.term, x))
		fact(p, fmt.aprintf("(=> (not (= %s 0)) (= (mod %s (pow2_%d %s)) 0))", x, x, n, v.term))
	case "count_leading_zeros":
		fact(p, fmt.aprintf("(= (= %s %d) (= %s 0))", v.term, n, x))
		fact(p, fmt.aprintf("(=> (< %s 0) (= %s 0))", x, v.term))
		fact(p, fmt.aprintf("(=> (< 0 %s) (and (<= (pow2_%d (- %d %s)) %s) (< %s (pow2_%d (- %d %s)))))", x, n, n - 1, v.term, x, x, n, n, v.term))
	}
	return v
}

// The bytes of a whole number in the opposite order.
@(private = "file")
swapped_bytes :: proc(p: ^Prover, given: Val) -> string {
	x, last := name_term(p, "Int", given.term, "of"), int(given.type.bits) - 8
	b := strings.builder_make()
	strings.write_string(&b, "(+ 0")
	for at := 0; at <= last; at += 8 {
		// `div` rounds down, so this is right for numbers below zero too.
		fmt.sbprintf(&b, " (* (mod (div %s %s) 256) %s)", x, power_text(uint(at)), power_text(uint(last - at)))
	}
	strings.write_string(&b, ")")
	return wrapped(strings.to_string(b), given.type)
}

// Sums that stop at the end of the type, or say that they went past it.
@(private = "file")
checked_sum :: proc(p: ^Prover, x, y: Val, name: string, node: ^ast.Node) -> []Val {
	if x.type.kind != .Int {
		return one(refuse_proof(p, node, "the prover does not know `%s` of the type `%s`", name, x.type.name))
	}
	op := strings.has_suffix(name, "_add") ? "+" : strings.has_suffix(name, "_sub") ? "-" : "*"
	exact := name_term(p, "Int", fmt.aprintf("(%s %s %s)", op, x.term, y.term), "exact")
	if strings.has_prefix(name, "saturating") {
		lo, hi := int_limits(x.type)
		return one({term = name_term(p, "Int", fmt.aprintf("(ite (< %s %s) %s (ite (> %s %s) %s %s))", exact, lo, lo, exact, hi, hi, exact)), type = x.type})
	}
	fits := name_term(p, "Bool", in_type(x.type, exact, "0"), "fits")
	v := unknown_val(p, x.type, "sum")
	fact(p, fmt.aprintf("(= %s (ite %s %s %s))", v.term, fits, exact, wrapped(exact, x.type)))
	vals := make([]Val, 2)
	vals[0], vals[1] = v, {term = negated(fits), type = ptype_of(p.types, "bool")}
	return vals
}

// What the pointer `arg` leads to.
@(private = "file")
target_of :: proc(p: ^Prover, arg: ^ast.Expr) -> PPlace {
	if whole := addressed(arg); whole != nil {
		return pplace_of(p, whole)
	}
	if part, named := named_place(p, arg); named {
		return part
	}
	v := val_of(p, arg)
	if p.refused == "" && !p.state.dead && v.type.kind != .Pointer {
		return no_place(p, arg, "the prover does not understand `%s`", short_text(p, arg))
	}
	return p.refused != "" || p.state.dead ? {} : pointed(p, v, arg)
}

// Whether the call writes to what its first argument points to.
@(private = "file")
is_store :: proc(name: string) -> bool {
	return !strings.contains(name, "_load") && !strings.contains(name, "fence")
}

// Memory that others may write at any time.
@(private = "file")
shared_vals :: proc(p: ^Prover, call: ^ast.Call_Expr, name: string) -> []Val {
	place := target_of(p, call.args[0])
	compares := strings.has_prefix(name, "atomic_compare_exchange")
	if is_store(name) {
		for arg in call.args[1:compares ? 3 : 2] {
			convert(p, val_of(p, arg, place.type), place.type, arg)
		}
	}
	if p.refused != "" || p.state.dead {
		return {}
	}
	read_place(p, place, call.args[0]) // it has to be something that the prover can follow
	if is_store(name) {
		write_place(p, place, unknown_val(p, place.type, "shared"), call)
	}
	vals := make([]Val, compares ? 2 : 1)
	vals[0] = unknown_val(p, place.type, "shared")
	if compares {
		vals[1] = unknown_val(p, ptype_of(p.types, "bool"), "exchanged")
	}
	return strings.contains(name, "_store") ? {} : vals
}

// The `x` of `(^T)(x)` and of `cast(^T)x`, nil for anything else.
@(private = "file")
cast_of :: proc(c: ^Check, e: ^ast.Expr) -> (inner, type: ^ast.Expr) {
	#partial switch n in ast.unparen_expr(e).derived {
	case ^ast.Call_Expr:
		if is_cast(c, n) {
			return ast.unparen_expr(n.args[0]), n.expr
		}
	case ^ast.Type_Cast:
		if n.tok.kind == .Cast {
			return ast.unparen_expr(n.expr), n.type
		}
	}
	return
}

// The `x` of `raw_data(x)`, nil for anything else.
raw_of :: proc(c: ^Check, e: ^ast.Expr) -> ^ast.Expr {
	call, is_call := ast.unparen_expr(e).derived.(^ast.Call_Expr)
	if !is_call || len(call.args) != 1 {
		return nil
	}
	callee, ok := callee_of(c, call)
	return ok && callee.called == "raw_data" && (callee.pkg == "runtime" || callee.pkg == "") ? call.args[0] : nil
}

// The size in bytes, 0 when it is not known.
@(private = "file")
bytes_of :: proc(type: ^PType) -> int {
	if type == nil {
		return 0
	}
	#partial switch type.kind {
	case .Int, .Float, .Enum:
		return int(type.bits / 8)
	case .Bool:
		return type.name == "bool" ? 1 : 0
	case .Unknown:
		close := strings.index_byte(type.name, ']')
		if !strings.has_prefix(type.name, "#simd[") || close < 0 {
			return 0
		}
		count := strconv.parse_int(type.name[len("#simd["):close]) or_else 0
		switch elem := type.name[close + 1:]; elem {
		case "u8", "i8":
			return count
		case "u16", "i16", "f16":
			return 2 * count
		case "u32", "i32", "f32":
			return 4 * count
		case "u64", "i64", "f64", "int", "uint":
			return 8 * count
		}
	}
	return 0
}

/*
Elements read or written as something else: `unaligned_load((^u32)(&xs[i]))`. All that is touched has to be there. What
is read is not known, and neither are the elements that are written.
*/
@(private = "file")
unaligned_vals :: proc(p: ^Prover, call: ^ast.Call_Expr, stores: bool) -> []Val {
	inner, named := cast_of(p.c, call.args[0])
	if inner == nil {
		return shared_vals(p, call, stores ? "unaligned_store" : "unaligned_load")
	}
	pointer := type_from(p, named)
	if pointer.kind != .Pointer || bytes_of(pointer.elem) == 0 {
		return one(refuse_proof(p, call, "the prover does not know how much `%s` touches", short_text(p, call)))
	}
	type := pointer.elem
	if stores {
		convert(p, val_of(p, call.args[1], type), type, call.args[1])
	}
	first, end := first_element(p, inner)
	if p.refused != "" || p.state.dead {
		return {}
	}
	size := bytes_of(first.type)
	if size == 0 {
		return one(refuse_proof(p, call, "the prover does not know the size of `%s`", first.type.name))
	}
	count := (bytes_of(type) + size - 1) / size
	last := element_after(first, count - 1)
	at := len(last.path) > 0 ? last.path[len(last.path) - 1].index : last.index
	must(p, fmt.aprintf("(< %s %s)", at, end), call, "`%s` can go past the end", short_text(p, call))
	if stores {
		for i in 0 ..< count {
			write_place(p, element_after(first, i), unknown_val(p, first.type, "written"), call)
		}
		return {}
	}
	return one(unknown_val(p, type, "loaded"))
}

@(private = "file")
element_after :: proc(first: PPlace, by: int) -> PPlace {
	n := first
	if len(n.path) == 0 {
		n.index = fmt.aprintf("(+ %s %d)", first.index, by)
		return n
	}
	path := make([]PStep, len(first.path))
	copy(path, first.path)
	path[len(path) - 1].index = fmt.aprintf("(+ %s %d)", path[len(path) - 1].index, by)
	n.path = path
	return n
}

// The element that `&xs[i]` or `raw_data(xs)` points to, and the index where its array ends.
@(private = "file")
first_element :: proc(p: ^Prover, e: ^ast.Expr) -> (first: PPlace, end: string) {
	if raw := raw_of(p.c, e); raw != nil {
		s := val_of(p, raw)
		if p.refused != "" || p.state.dead {
			return
		}
		if s.type.kind != .Slice {
			return no_place(p, e, "the prover does not understand `%s`", short_text(p, e)), ""
		}
		s.term = name_term(p, "Slice", s.term, "slice")
		from, to := slice_ends(s)
		return {kind = .Heap, object = fmt.aprintf("(s_obj %s)", s.term), index = from, from = s.type.elem, type = s.type.elem}, to
	}
	whole := addressed(e)
	n: ^ast.Index_Expr
	if whole != nil {
		n = ast.unparen_expr(whole).derived.(^ast.Index_Expr) or_else nil
	}
	if n == nil || calls_something(n.expr) && raw_of(p.c, n.expr) == nil {
		return no_place(p, e, "the prover cannot follow the address `%s`", short_text(p, e)), ""
	}
	first = pplace_of(p, n)
	if p.refused != "" || p.state.dead {
		return
	}
	over := raw_of(p.c, n.expr)
	xs := behind_pointer(p, pplace_of(p, over != nil ? over : n.expr), n.expr)
	if xs.type.kind == .Array {
		return first, fmt.aprint(xs.type.count)
	}
	_, end = slice_ends(read_place(p, xs, n.expr))
	return
}

@(private = "file")
slice_ends :: proc(s: Val) -> (from, to: string) {
	if s.type.dynamic_array {
		return "0", fmt.aprintf("(s_len %s)", s.term)
	}
	return fmt.aprintf("(s_off %s)", s.term), fmt.aprintf("(+ (s_off %s) (s_len %s))", s.term, s.term)
}

intrinsic_effects :: proc(r: ^Region, call: ^ast.Call_Expr, name: string) {
	pointer := strings.has_prefix(name, "atomic_") || strings.has_prefix(name, "volatile_") || strings.has_prefix(name, "non_temporal_")
	if !pointer && name != "unaligned_store" || !is_store(name) {
		return
	}
	arg := call.args[0]
	if inner, _ := cast_of(r.c, arg); inner != nil {
		if raw := raw_of(r.c, inner); raw != nil {
			type := type_in(r, raw)
			if cut, is_part := cut_write(r, raw); is_part {
				add_write(r, cut)
			} else if type.kind == .Slice {
				add_write(r, {heap = type.elem.name, root = root_of(r, raw)})
			} else {
				no_effects_known(r, "`%s` writes to `%s`", name, type.name)
			}
			return
		}
		arg = inner
	}
	if whole := addressed(arg); whole != nil {
		w, _ := write_to(r, whole)
		add_write(r, w)
	} else if part, ok := named_write(r, arg); ok {
		add_write(r, part)
	} else if type := type_in(r, arg); type.kind == .Pointer {
		add_write(r, {heap = type.elem.name, root = root_of(r, arg)})
	} else {
		no_effects_known(r, "`%s` writes to `%s`", name, type.name)
	}
}

// An allocator given to `make` or `new`. Which one it is changes nothing here.
is_allocator :: proc(c: ^Check, arg: ^ast.Expr) -> bool {
	given := arg
	if pair, named := arg.derived.(^ast.Field_Value); named {
		given = pair.value
	}
	return type_of(c, given) == "Allocator"
}

// What `make`, `new` and `append` give when the error is asked for too: memory may run out then.
allocation_vals :: proc(p: ^Prover, call: ^ast.Call_Expr, name: string) -> []Val {
	if name == "append" && (len(call.args) != 2 || is_spread(call)) {
		return one(refuse_proof(p, call, "`%s` can fail after it has added a part", short_text(p, call)))
	}
	for arg in call.args {
		if !is_allocator(p.c, arg) && calls_something(arg) {
			return one(refuse_proof(p, call, "the prover does not know what is done when `%s` fails", short_text(p, call)))
		}
	}
	error_type := ptype_of(p.types, "Allocator_Error")
	if "Mode_Not_Implemented" not_in error_type.members {
		return one(refuse_proof(p, call, "the prover does not know the type `Allocator_Error`"))
	}
	failed := unknown_term(p, "Bool", "failed")
	before := copy_pstate(p.state)
	narrow(p, negated(failed))
	v := runtime_vals(p, call, name, nil, 1)
	if p.refused != "" || len(v) != 1 {
		return {}
	}
	if !p.state.dead {
		taken := p.state
		p.state = before
		narrow(p, failed)
		p.state = join_pstates(p, {taken, p.state})
	}
	zero, _ := zero_of(v[0].type)
	vals := make([]Val, 2)
	vals[0] = {term = name_term(p, v[0].type.sort, fmt.aprintf("(ite %s %s %s)", failed, zero, v[0].term)), type = v[0].type}
	vals[1] = unknown_val(p, error_type, "error")
	fact(p, fmt.aprintf("(= (= %s 0) (not %s))", vals[1].term, failed))
	return vals
}
