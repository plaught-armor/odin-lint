package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:strconv"
import "core:strings"

/*
Bit sets, matrices and parts of vectors.

A bit set is a map from numbers to true or false. Odin does not check what is put into one: a member that does not fit
is lost, or sets a bit that belongs to nothing. So the prover asks that every member fits.

A matrix is kept row by row. What its arithmetic gives is not followed, as is said of other sums of floats too: any
number can come out, NaN included.
*/

// "bit_set[Kind; u32]" or "bit_set[0..=14]".
bit_set_type :: proc(t: ^PTypes, type: ^PType, s: string) {
	inside := s[len("bit_set["):len(s) - 1]
	under: ^PType
	if semicolon := strings.index_byte(inside, ';'); semicolon >= 0 {
		if under = ptype_of(t, inside[semicolon + 1:]); under.kind != .Int {
			return
		}
		inside = strings.trim_space(inside[:semicolon])
	}
	low, high, elem := set_reach(t, inside)
	if elem == nil || high < low || high - low >= 128 {
		return
	}
	type.kind, type.sort = .Bit_Set, "(Array Int Bool)"
	type.low, type.count, type.elem = low, int(high - low) + 1, elem
	if under != nil {
		type.bits = under.bits
		return
	}
	type.bits = 8
	for type.bits < uint(type.count) {
		type.bits *= 2
	}
}

@(private = "file")
set_reach :: proc(t: ^PTypes, inside: string) -> (low, high: i128, elem: ^PType) {
	if dots := strings.index(inside, "..="); dots >= 0 {
		low_ok, high_ok: bool
		low, low_ok = strconv.parse_i128(inside[:dots])
		high, high_ok = strconv.parse_i128(inside[dots + len("..="):])
		return low, high, low_ok && high_ok ? ptype_of(t, "int") : nil
	}
	elem = ptype_of(t, inside)
	if elem.kind != .Enum || !elem.closed || len(elem.members) == 0 {
		return 0, 0, nil
	}
	low, high = max(i128), min(i128)
	for _, value in elem.members {
		low, high = min(low, value), max(high, value)
	}
	return
}

// "matrix[3, 4]f32"
matrix_type :: proc(t: ^PTypes, type: ^PType, s: string) {
	comma, close := strings.index_byte(s, ','), strings.index_byte(s, ']')
	if comma < 0 || close < comma {
		return
	}
	rows, rows_ok := strconv.parse_int(strings.trim_space(s[len("matrix["):comma]))
	columns, columns_ok := strconv.parse_int(strings.trim_space(s[comma + 1:close]))
	elem := ptype_of(t, s[close + 1:])
	if !rows_ok || !columns_ok || elem.kind != .Float {
		return
	}
	type.kind, type.elem, type.columns, type.count = .Matrix, elem, columns, rows * columns
	type.sort = fmt.aprintf("(Array Int %s)", elem.sort)
}

@(private = "file")
is_in_reach :: proc(type: ^PType, v: Val) -> string {
	last := type.low + i128(type.count) - 1
	if v.whole {
		return v.value >= type.low && v.value <= last ? "true" : "false"
	}
	return fmt.aprintf("(<= %s %s %s)", int_text(type.low), v.term, int_text(last))
}

// Something that is put into a set, or looked for in one.
@(private = "file")
set_member :: proc(p: ^Prover, e: ^ast.Expr, type: ^PType) -> Val {
	v := val_of(p, e, type.elem.kind == .Enum ? type.elem : nil)
	if p.refused != "" {
		return v
	}
	if !is_whole_type(v.type) && v.type.kind != .Enum {
		return refuse_proof(p, e, "the prover does not know `%s` as a member of a set", short_text(p, e))
	}
	return v
}

// Something that is put into a set.
@(private = "file")
new_member :: proc(p: ^Prover, e: ^ast.Expr, type: ^PType) -> Val {
	v := set_member(p, e, type)
	if in_reach := is_in_reach(type, v); p.refused == "" && in_reach != "true" {
		must(p, in_reach, e, "`%s` can be outside `%s`", short_text(p, e), type.name)
	}
	return v
}

// Odin cuts `x` down to the size of the set before it looks. In a set of 8 bits 259 is found where 3 is.
@(private = "file")
is_not_cut :: proc(type: ^PType, v: Val) -> string {
	last := int_text(type.low + i128(type.count) - 1)
	size := power_text(type.bits)
	return fmt.aprintf("(< (- %s %s) %s (+ %s %s))", last, size, v.term, int_text(type.low), size)
}

// `x in set` and `x not_in set`
membership :: proc(p: ^Prover, n: ^ast.Binary_Expr) -> Val {
	set := val_of(p, n.right)
	if p.refused != "" {
		return set
	}
	if set.type.kind != .Bit_Set {
		return refuse_proof(p, n, "the prover does not know what is in a `%s`", set.type.name)
	}
	v := set_member(p, n.left, set.type)
	if is_in_reach(set.type, v) != "true" && !p.spec {
		must(
			p, is_not_cut(set.type, v), n.left,
			"`%s` can be so far outside `%s` that it is taken for another number", short_text(p, n.left), set.type.name,
		)
	}
	term := both(is_in_reach(set.type, v), fmt.aprintf("(select %s %s)", set.term, v.term))
	return {term = n.op.kind == .In ? term : negated(term), type = ptype_of(p.types, "bool")}
}

@(private = "file")
both :: proc(a, b: string) -> string {
	return a == "true" ? b : a == "false" ? a : fmt.aprintf("(and %s %s)", a, b)
}

// `{.A, .B}`
set_val :: proc(p: ^Prover, n: ^ast.Comp_Lit, type: ^PType) -> Val {
	term := zero_of(type) or_else ""
	for elem in n.elems {
		v := new_member(p, elem, type)
		term = fmt.aprintf("(store %s %s true)", term, v.term)
	}
	return {term = name_term(p, type.sort, term, "set"), type = type}
}

set_arith :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val, node: ^ast.Node) -> Val {
	without :: proc(a, b: string) -> string {
		return fmt.aprintf("((_ map and) %s ((_ map not) %s))", a, b)
	}
	term: string
	#partial switch op {
	case .Add, .Or:
		term = fmt.aprintf("((_ map or) %s %s)", a.term, b.term)
	case .And:
		term = fmt.aprintf("((_ map and) %s %s)", a.term, b.term)
	case .Sub, .And_Not:
		term = without(a.term, b.term)
	case .Xor:
		term = fmt.aprintf("((_ map or) %s %s)", without(a.term, b.term), without(b.term, a.term))
	case:
		return refuse_proof(p, node, "the prover does not know this arithmetic on `%s`", a.type.name)
	}
	return {term = name_term(p, a.type.sort, term, "set"), type = a.type}
}

// `~set`, but only if every number in reach is a member: of the others it is not clear what becomes of them.
set_complement :: proc(p: ^Prover, v: Val, node: ^ast.Node) -> Val {
	if v.type.elem.kind == .Enum {
		seen: map[i128]bool
		for _, value in v.type.elem.members {
			seen[value] = true
		}
		if len(seen) != v.type.count {
			return refuse_proof(p, node, "the prover does not know `~` of `%s`, whose enum has gaps", v.type.name)
		}
	}
	return {term = name_term(p, v.type.sort, fmt.aprintf("((_ map not) %s)", v.term), "set"), type = v.type}
}

// Every member in reach put into `form`, all of them joined by `join`.
each_member :: proc(type: ^PType, join, form, a, b: string) -> string {
	out := strings.builder_make()
	fmt.sbprintf(&out, "(%s", join)
	for i in 0 ..< type.count {
		at := int_text(type.low + i128(i))
		x := fmt.aprintf("(select %s %s)", a, at)
		if b == "" {
			fmt.sbprintf(&out, form, x)
		} else {
			fmt.sbprintf(&out, form, x, fmt.aprintf("(select %s %s)", b, at))
		}
	}
	strings.write_string(&out, ")")
	return strings.to_string(out)
}

// `<=` asks whether one set is a part of the other, `<` whether it is a smaller part.
compare_sets :: proc(op: tokenizer.Token_Kind, a, b: Val) -> string {
	x, y := a.term, b.term
	if op == .Gt || op == .Gt_Eq {
		x, y = y, x
	}
	part := each_member(a.type, "and true", " (=> %s %s)", x, y)
	if op == .Lt_Eq || op == .Gt_Eq {
		return part
	}
	return fmt.aprintf("(and %s (not %s))", part, equal_terms(a.type, x, y))
}

// `card(set)`
card_val :: proc(p: ^Prover, call: ^ast.Call_Expr) -> Val {
	v := val_of(p, call.args[0])
	if p.refused != "" {
		return v
	}
	if v.type.kind != .Bit_Set {
		return refuse_proof(p, call, "the prover does not know `%s`", short_text(p, call))
	}
	term := each_member(v.type, "+ 0", " (ite %s 1 0)", v.term, "")
	return {term = name_term(p, "Int", term, "card"), type = ptype_of(p.types, p.spec ? "untyped integer" : "int")}
}

// `for x in set` goes through all numbers in reach, and passes over those that are not in the set.
set_range :: proc(p: ^Prover, loop: ^Turning, set: Val) {
	if len(loop.vals) > 1 {
		refuse_proof(p, loop.node, "the prover does not know a second variable in a loop over a set")
		return
	}
	loop.kind, loop.closed = .Range, true
	loop.members = name_term(p, set.type.sort, set.term, "over")
	loop.low, loop.high = int_val(set.type.low, set.type.elem), int_val(set.type.low + i128(set.type.count) - 1, set.type.elem)
}

// `m[row, column]`
matrix_place :: proc(p: ^Prover, n: ^ast.Matrix_Index_Expr, base: PPlace) -> PPlace {
	type := base.type
	if type.kind != .Matrix {
		return no_place(p, n, "the prover cannot index `%s`", short_text(p, n.expr))
	}
	row, column := val_of(p, n.row_index), val_of(p, n.column_index)
	if p.refused != "" {
		return base
	}
	if !is_whole_type(row.type) || !is_whole_type(column.type) {
		return no_place(p, n, "the prover does not understand `%s`", short_text(p, n))
	}
	matrix_index_fits(p, row, type.count / type.columns, n.row_index, n, "rows")
	matrix_index_fits(p, column, type.columns, n.column_index, n, "columns")
	at := fmt.aprintf("(+ (* %d %s) %s)", type.columns, row.term, column.term)
	if row.whole && column.whole {
		at = int_text(row.value * i128(type.columns) + column.value)
	}
	return with_step(base, {from = type, index = at}, type.elem)
}

@(private = "file")
matrix_index_fits :: proc(p: ^Prover, v: Val, count: int, e: ^ast.Expr, n: ^ast.Matrix_Index_Expr, what: string) {
	if v.whole && v.value >= 0 && v.value < i128(count) {
		return
	}
	must(
		p, fmt.aprintf("(and (<= 0 %s) (< %s %d))", v.term, v.term, count), e,
		"index `%s` can be out of range, `%s` has %d %s", short_text(p, e), short_text(p, n.expr), count, what,
	)
}

// Whether two types that are written alike for the solver also mean the same.
same_shape :: proc(a, b: ^PType) -> bool {
	if a.kind != .Bit_Set && a.kind != .Matrix && b.kind != .Bit_Set && b.kind != .Matrix {
		return true
	}
	return a.kind == b.kind && a.count == b.count && a.low == b.low && a.columns == b.columns && a.elem == b.elem
}

// The name as the compiler writes it.
set_type_name :: proc(p: ^Prover, n: ^ast.Bit_Set_Type) -> string {
	under := ""
	if n.underlying != nil {
		if under = type_name_from(p, n.underlying); under == "" {
			return ""
		}
		under = fmt.aprintf("; %s", under)
	}
	if range, ok := ast.unparen_expr(n.elem).derived.(^ast.Binary_Expr); ok {
		low, high := val_of(p, range.left), val_of(p, range.right)
		if !low.whole || !high.whole {
			return ""
		}
		last := range.op.kind == .Range_Half ? high.value - 1 : high.value
		return fmt.aprintf("bit_set[%d..=%d%s]", low.value, last, under)
	}
	elem := type_name_from(p, n.elem)
	return elem == "" ? "" : fmt.aprintf("bit_set[%s%s]", elem, under)
}

matrix_type_name :: proc(p: ^Prover, n: ^ast.Matrix_Type) -> string {
	rows, columns := val_of(p, n.row_count), val_of(p, n.column_count)
	elem := type_name_from(p, n.elem)
	if !rows.whole || !columns.whole || elem == "" {
		return ""
	}
	return fmt.aprintf("matrix[%d, %d]%s", rows.value, columns.value, elem)
}

// The type of `q.w`, or nil.
quaternion_part :: proc(p: ^Prover, type: ^PType, name: string) -> ^PType {
	if !type.inexact || len(name) != 1 || strings.index_byte("xyzw", name[0]) < 0 {
		return nil
	}
	switch type.name {
	case "quaternion64":
		return ptype_of(p.types, "f16")
	case "quaternion128":
		return ptype_of(p.types, "f32")
	case "quaternion256":
		return ptype_of(p.types, "f64")
	}
	return nil
}

is_matrix :: proc(v: Val) -> bool {
	return v.type != nil && v.type.kind == .Matrix
}

matrix_arith :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val, node: ^ast.Node) -> Val {
	if type := matrix_result(p, op, a, b); type != nil && p.refused == "" {
		return unknown_val(p, type, "matrix")
	}
	return refuse_proof(p, node, "the prover does not know the arithmetic in `%s`", short_text(p, node))
}

@(private = "file")
matrix_result :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val) -> ^PType {
	number :: proc(v: Val) -> bool {
		return v.type.kind == .Float || v.type.kind == .Untyped_Int
	}
	shaped :: proc(p: ^Prover, rows, columns: int, elem: ^PType) -> ^PType {
		return ptype_of(p.types, fmt.aprintf("matrix[%d, %d]%s", rows, columns, elem.name))
	}
	if a.type == nil || b.type == nil {
		return nil
	}
	if op != .Mul {
		return (op == .Add || op == .Sub) && a.type == b.type ? a.type : nil
	}
	if number(b) {
		return a.type
	}
	if number(a) || a.type == b.type && a.type.count == a.type.columns * a.type.columns {
		return b.type
	}
	left, right := a.type, b.type
	switch {
	case left.kind == .Matrix && right.kind == .Matrix:
		if left.elem == right.elem && left.columns == right.count / right.columns {
			return shaped(p, left.count / left.columns, right.columns, left.elem)
		}
	case left.kind == .Matrix && right.kind == .Array:
		if left.elem == right.elem && left.columns == right.count {
			rows := left.count / left.columns
			return rows == left.columns ? right : shaped(p, rows, 1, left.elem) // as Odin has it
		}
	case left.kind == .Array && right.kind == .Matrix:
		rows := right.count / right.columns
		if left.elem == right.elem && rows == left.count {
			return rows == right.columns ? left : shaped(p, 1, right.columns, left.elem)
		}
	}
	return nil
}

// `v.xz`: some elements of a vector, as a new vector. Odin allows writing to them too; the prover does not.
swizzled :: proc(p: ^Prover, base: PPlace, name: string, node: ^ast.Node) -> (place: PPlace, ok: bool) {
	type := base.type
	if len(name) < 2 || len(name) > 4 {
		return
	}
	at: [4]int
	for letters in ([]string{"xyzw", "rgba"}) {
		fits := true
		for i in 0 ..< len(name) {
			at[i] = strings.index_byte(letters, name[i])
			fits &&= at[i] >= 0 && at[i] < type.count
		}
		ok ||= fits
		if fits {
			break
		}
	}
	made := ptype_of(p.types, fmt.aprintf("[%d]%s", len(name), type.elem.name))
	zero, known := zero_of(made)
	if !ok || !known {
		return {}, false
	}
	whole := read_place(p, base, node)
	term := zero
	for i in 0 ..< len(name) {
		part := settled(p, {term = fmt.aprintf("(select %s %d)", whole.term, at[i]), type = type.elem})
		term = fmt.aprintf("(store %s %d %s)", term, i, part.term)
	}
	v := Val{term = name_term(p, made.sort, term, "array"), type = made}
	return {kind = .Value, base = v, from = made, type = made}, true
}
