package odin_lint

import "core:fmt"
import "core:odin/ast"

/*
`f(&g.size[i])` gives a procedure the address of a part of something bigger. The heaps have no pointers into the middle
of an element, so the part is lent: it is copied to an object of its own, the call works on that, and afterwards the
part gets the value it has there. This is the same as the real thing as long as nobody can tell the two apart. So the
procedure must have no other way to the whole, and must not keep the pointer.
*/

Loan :: struct {
	place: PPlace, // the part
	copy:  PPlace, // where it is during the call
	param: int,
	node:  ^ast.Node,
	low:   string, // of a slice: the range in the array that is lent
	high:  string,
}

// The `x` of an argument `&x`, nil for any other.
addressed :: proc(arg: ^ast.Expr) -> ^ast.Expr {
	address, ok := ast.unparen_expr(arg).derived.(^ast.Unary_Expr)
	return ok && address.op.kind == .And ? address.expr : nil
}

// Whether the place is a part of something bigger, of the type that the parameter points to.
is_part :: proc(place: PPlace, type: ^PType) -> bool {
	return place.kind == .Heap && len(place.path) > 0 && type.kind == .Pointer && place.type == type.elem
}

// Puts the parts where the procedure can point to them, once all arguments are worked out.
lend_all :: proc(p: ^Prover, info: ^PProc, loans: []Loan, vals: []Val, call: ^ast.Call_Expr) {
	for &loan, i in loans {
		if why := cannot_lend(p, info, loan); why != "" {
			refuse_proof(p, loan.node, "the prover cannot follow the address `%s`: %s", short_text(p, loan.node), why)
			return
		}
		for other in loans[:i] {
			if other.place.from == loan.place.from && !(only_reads(info, loan) && only_reads(info, other)) {
				must(
					p, apart(loan.place, other.place), loan.node,
					"`%s` can overlap with `%s`", short_text(p, loan.node), short_text(p, other.node),
				)
			}
		}
	}
	for &loan in loans {
		if loan.low != "" {
			vals[loan.param] = lend_cut(p, &loan)
			continue
		}
		type := loan.place.type
		loan.copy = {kind = .Heap, object = new_object(p), index = "0", from = type, type = type}
		write_place(p, loan.copy, read_place(p, loan.place, loan.node), loan.node)
		vals[loan.param] = {term = fmt.aprintf("(ptr %s 0)", loan.copy.object), type = info.params[loan.param].type}
	}
}

// The parts get what the procedure made of their copies.
take_back :: proc(p: ^Prover, info: ^PProc, loans: []Loan) {
	for loan in loans {
		if p.state.dead || p.refused != "" {
			return
		}
		if info.effects.anything || writes_heap(info, info.params[loan.param].type.elem) {
			write_place(p, loan.place, read_place(p, loan.copy, loan.node), loan.node)
		}
	}
}

@(private = "file")
writes_heap :: proc(info: ^PProc, type: ^PType) -> bool {
	for w in info.effects.writes {
		if w.heap == type.name {
			return true
		}
	}
	return false
}

// Why a copy would not do, "" when it does.
@(private = "file")
cannot_lend :: proc(p: ^Prover, info: ^PProc, loan: Loan) -> string {
	if info.effects.unknown != "" {
		return fmt.aprintf("what `%s` changes is not known", info.name)
	}
	whole := loan.place.from
	reads := only_reads(info, loan)
	for param in info.params {
		if !reads && leads_to(param.type, whole) {
			return fmt.aprintf("`%s` can reach the whole `%s` through `%s`", info.name, whole.name, param.name)
		}
	}
	for index in info.effects.globals {
		// The memory of a global is reached without a pointer.
		if !reads && holds_or_leads_to(ptype_of(p.types, entity_type(info.c, index)), whole) {
			return fmt.aprintf("`%s` can reach the whole `%s` through `%s`", info.name, whole.name, entity(info.c, index).name)
		}
	}
	for type in info.effects.gives {
		if holds_or_leads_to(ptype_of(p.types, type), whole) {
			return fmt.aprintf("`%s` calls code that may give it the whole `%s`", info.name, whole.name)
		}
	}
	for result in info.results {
		if can_keep(result.type, info.params[loan.param].type) {
			return fmt.aprintf("`%s` may give the pointer back", info.name)
		}
	}
	for w in info.effects.writes {
		written := w.heap == "" ? entity_type(info.c, w.root.base) : w.heap
		if can_keep(ptype_of(p.types, written), info.params[loan.param].type) {
			return fmt.aprintf("`%s` may keep the pointer in a `%s`", info.name, written)
		}
	}
	return ""
}

// Whether the procedure changes neither the part nor anything that it could be in. Then it cannot tell the copy from
// the part, however else it can reach that.
@(private = "file")
only_reads :: proc(info: ^PProc, loan: Loan) -> bool {
	if info.effects.anything {
		return false
	}
	lent := info.params[loan.param].type.elem
	for w in info.effects.writes {
		if w.heap == "" || w.heap == loan.place.from.name || w.heap == lent.name {
			return false
		}
	}
	return true
}

// Whether something of the type `type` can hold the pointer or slice, or one into it.
@(private = "file")
can_keep :: proc(type, lent: ^PType) -> bool {
	return lent.kind == .Slice ? leads_to(type, lent.elem) : holds_or_leads_to(type, lent)
}

// Whether the value itself is, or has in it or behind its pointers, something of the type `target`.
@(private = "file")
holds_or_leads_to :: proc(type, target: ^PType) -> bool {
	seen: map[^PType]bool
	return search_type(type, target, true, &seen)
}

// The same, but only behind the pointers: the value itself is a copy that belongs to nobody else.
@(private = "file")
leads_to :: proc(type, target: ^PType) -> bool {
	seen: map[^PType]bool
	return search_type(type, target, false, &seen)
}

@(private = "file")
search_type :: proc(type, target: ^PType, counts: bool, seen: ^map[^PType]bool) -> bool {
	if type == nil {
		return true
	}
	if counts {
		if type == target {
			return true
		}
		if seen[type] {
			return false
		}
		seen[type] = true
	}
	switch type.kind {
	case .Unknown:
		return !type.inexact
	case .Int, .Untyped_Int, .Bool, .Float, .Enum, .Bit_Set:
		return false
	case .Struct:
		for f in type.fields {
			if search_type(f.type, target, counts, seen) {
				return true
			}
		}
		return false
	case .Array, .Matrix:
		return search_type(type.elem, target, counts, seen)
	case .Slice:
		return (!type.string_like || type.elem == target) && search_type(type.elem, target, true, seen)
	case .Pointer:
		return search_type(type.elem, target, true, seen)
	}
	return true
}

// That two parts of the same kind of thing have nothing in common.
@(private = "file")
apart :: proc(a, b: PPlace) -> string {
	ways := fmt.aprintf("(not (= %s %s)) (not (= %s %s))", a.object, b.object, a.index, b.index)
	for i in 0 ..< min(len(a.path), len(b.path)) {
		x, y := a.path[i], b.path[i]
		if x.from.kind == .Struct {
			if x.field != y.field {
				return "true"
			}
			continue
		}
		ways = fmt.aprintf("%s (not (= %s %s))", ways, x.index, y.index)
	}
	return fmt.aprintf("(or %s)", ways)
}

// What the assignment to a part that is lent for `param` writes. Not `ok` when the argument is no such part.
part_write :: proc(r: ^Region, arg: ^ast.Expr, type: ^PType) -> (whole: Write, ok: bool) {
	if arg == nil {
		return
	}
	if type.kind == .Slice {
		return cut_write(r, arg)
	}
	if type.kind != .Pointer {
		return
	}
	if inner := addressed(arg); inner != nil {
		whole, _ = write_to(r, inner)
	} else {
		whole = named_write(r, arg) or_return
	}
	return whole, whole.heap != type.elem.name // else it is an element of a heap itself
}

// Whether the write goes to the copy of a part that is lent for parameter `i`. `lent_effects` says what that means.
is_to_copy :: proc(r: ^Region, info: ^PProc, call: ^ast.Call_Expr, w: Write, i: int) -> bool {
	type := info.params[i].type
	if w.root.path != "" || type.kind != .Pointer && type.kind != .Slice || w.heap != type.elem.name {
		return false
	}
	_, ok := part_write(r, argument_of(info, call, i), type)
	return ok
}

// What a procedure does to the parts that it is lent, seen from the call: it writes to the whole. It may do so through
// any pointer of that type, so all its writes to such memory count.
lent_effects :: proc(r: ^Region, info: ^PProc, call: ^ast.Call_Expr) {
	for param, i in info.params {
		whole, ok := part_write(r, argument_of(info, call, i), param.type)
		if !ok {
			continue
		}
		r.effects.makes = true
		add_write(r, {heap = param.type.elem.name, root = NEW_MEMORY})
		written := info.effects.anything
		for w in info.effects.writes {
			if w.heap == param.type.elem.name {
				written = true
				whole.grows ||= w.grows
			}
		}
		if written {
			add_write(r, whole)
		}
	}
}
