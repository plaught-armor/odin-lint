package odin_lint

import "core:fmt"
import "core:odin/ast"

/*
`g.size[a:b]` where `size` is an array inside something bigger. The heaps have no pointers into the middle of an
element, so there is no value for such a slice. As the argument of a call the array is lent, like the `x` of `&x`: see
`prove_lent.odin`. `for x in g.size[a:b]` needs no slice at all, it goes over the array itself. Everywhere else the
prover refuses it.
*/

// The slice expression that `e` is, when it cuts an array. `own` is the variable, when the array is one: that has an
// object of its own, unless the variable is another name for a part of something.
@(private = "file")
array_cut :: proc(all: ^Prove, c: ^Check, e: ^ast.Expr) -> (cut: ^ast.Slice_Expr, own: i32) {
	n, ok := ast.unparen_expr(e).derived.(^ast.Slice_Expr)
	if !ok {
		return nil, -1
	}
	type := ptype_of(&all.types, type_of(c, n.expr))
	through := type != nil && type.kind == .Pointer
	if through {
		type = type.elem
	}
	if type == nil || type.kind != .Array {
		return nil, -1
	}
	if ident, is_name := ast.unparen_expr(n.expr).derived.(^ast.Ident); is_name && !through {
		return n, entity_at(c, ident.pos.offset)
	}
	return n, -1
}

@(private = "file")
part_cut :: proc(p: ^Prover, e: ^ast.Expr) -> ^ast.Slice_Expr {
	if p.spec {
		return nil
	}
	cut, own := array_cut(p.all, p.c, e)
	return own >= 0 && own not_in p.places ? nil : cut
}

// The array that `e` cuts and the range, when that array is a part of something bigger.
cut_place :: proc(p: ^Prover, e: ^ast.Expr) -> (place: PPlace, low, high: string, ok: bool) {
	cut := part_cut(p, e)
	if cut == nil {
		return
	}
	place = pplace_of(p, cut.expr)
	if p.refused == "" && place.type.kind == .Pointer {
		place = pointed(p, read_place(p, place, cut.expr), cut.expr)
	}
	if p.refused == "" && place.type.kind != .Array {
		refuse_proof(p, cut, "the prover cannot slice `%s`", short_text(p, cut.expr))
	}
	if p.refused != "" {
		return place, "0", "0", true
	}
	low, high = cut_range(p, cut, fmt.aprint(place.type.count))
	return place, low, high, true
}

// The `a` and `b` of `x[a:b]`, asked to be within the length of `x`.
cut_range :: proc(p: ^Prover, n: ^ast.Slice_Expr, length: string) -> (low, high: string) {
	low, high = "0", length
	if n.low != nil {
		low = val_of(p, n.low).term
	}
	if n.high != nil {
		high = val_of(p, n.high).term
	}
	if n.low != nil || n.high != nil {
		must(p, fmt.aprintf("(<= 0 %s %s %s)", low, high, length), n, "the range of `%s` can be wrong", short_text(p, n))
	}
	return
}

// `arg` as a loan of the array that it cuts. Not `ok` when it is anything else.
cut_loan :: proc(p: ^Prover, arg: ^ast.Expr, type: ^PType) -> (loan: Loan, ok: bool) {
	if type != nil && (type.kind != .Slice || type.dynamic_array) {
		return
	}
	loan.place, loan.low, loan.high = cut_place(p, arg) or_return
	loan.node = arg
	if p.refused == "" && loan.place.kind != .Heap && loan.place.kind != .Var {
		refuse_proof(p, arg, "the prover cannot slice `%s` here", short_text(p, arg))
	}
	if type != nil && p.refused == "" && loan.place.type.elem != type.elem {
		refuse_proof(p, arg, "the prover cannot make a `%s` of `%s`", type.name, short_text(p, arg))
	}
	return loan, true
}

// Puts the array where a slice can lead to it.
lend_cut :: proc(p: ^Prover, loan: ^Loan) -> Val {
	array := loan.place.type
	loan.copy = {kind = .Row, object = new_object(p), from = array, type = array}
	write_place(p, loan.copy, read_place(p, loan.place, loan.node), loan.node)
	term := fmt.aprintf("(slice %s %s (- %s %s))", loan.copy.object, loan.low, loan.high, loan.low)
	return {term = name_term(p, "Slice", term, "slice"), type = ptype_of(p.types, fmt.aprintf("[]%s", array.elem.name))}
}

// What a write to the elements of `e` is, when that is a slice of an array in something bigger.
cut_write :: proc(r: ^Region, e: ^ast.Expr) -> (w: Write, ok: bool) {
	cut, own := array_cut(r.all, r.c, e)
	if cut == nil || own >= 0 && own not_in r.aliases && own not_in r.all.aliases {
		return
	}
	if part, is_name := named_write(r, cut.expr); is_name {
		return part, true
	}
	if type := type_in(r, cut.expr); type.kind == .Pointer {
		return {heap = type.elem.name, root = root_of(r, cut.expr)}, true
	}
	w, _ = write_to(r, cut.expr)
	return w, true
}
