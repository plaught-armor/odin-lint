package odin_lint

import "core:fmt"
import "core:math/bits"
import "core:odin/ast"
import tf "core:odin/tool-format"
import "core:odin/tokenizer"
import "core:strconv"
import "core:strings"

/*
Works out what an expression is, as a term of the solver, and asks on the way whether anything in it can go wrong.

In a contract the same code runs with `spec` set: integers have no limit, nothing is asked, and names are looked up by
their text, as the compiler has not seen the contract.
*/

val_of :: proc(p: ^Prover, e: ^ast.Expr, want: ^PType = nil) -> Val {
	if p.refused != "" || p.state.dead || e == nil {
		type := want != nil ? want : ptype_of(p.types, "int")
		return {term = zero_of(type) or_else "0", type = type}
	}
	#partial switch n in e.derived {
	case ^ast.Paren_Expr:
		return val_of(p, n.expr, want)
	case ^ast.Basic_Lit:
		return literal(p, n, want)
	case ^ast.Ident:
		return ident_val(p, n)
	case ^ast.Implicit_Selector_Expr:
		return member_val(p, n, n.field.name, want)
	case ^ast.Selector_Expr:
		if v, ok := named_val(p, n); ok {
			return v
		}
		return read_place(p, pplace_of(p, e), e)
	case ^ast.Index_Expr, ^ast.Deref_Expr, ^ast.Matrix_Index_Expr:
		return read_place(p, pplace_of(p, e), e)
	case ^ast.Slice_Expr:
		return slice_val(p, n)
	case ^ast.Unary_Expr:
		return unary_val(p, n, want)
	case ^ast.Binary_Expr:
		return binary_val(p, n, want)
	case ^ast.Ternary_If_Expr:
		return either_val(p, n, want)
	case ^ast.Or_Else_Expr:
		return or_else_val(p, n, want)
	case ^ast.Comp_Lit:
		return compound_val(p, n, want)
	case ^ast.Type_Cast:
		if n.tok.kind == .Cast {
			return cast_val(p, val_of(p, n.expr), type_from(p, n.type), e)
		}
	case ^ast.Auto_Cast:
		return want == nil ? refuse_proof(p, e, "`auto_cast` to a type the prover does not know") : cast_val(p, val_of(p, n.expr), want, e)
	case ^ast.Call_Expr, ^ast.Or_Return_Expr:
		vals := eval_all(p, e, want)
		if len(vals) > 0 { // several results only if the rest are optional
			return vals[0]
		}
		return val_of(p, nil, want)
	}
	return refuse_proof(p, e, "the prover does not understand `%s`", short_text(p, e))
}

short_text :: proc(p: ^Prover, node: ^ast.Node) -> string {
	if p.spec {
		return "this contract"
	}
	text := text_of(p.c, node)
	if line := strings.index_byte(text, '\n'); line >= 0 {
		text = text[:line]
	}
	return len(text) > 60 ? fmt.aprintf("%s...", text[:60]) : text
}

int_val :: proc(value: i128, type: ^PType) -> Val {
	return {term = int_text(value), type = type, whole = true, value = value}
}

math_int :: proc(p: ^Prover, term: string) -> Val {
	return {term = term, type = ptype_of(p.types, "untyped integer")}
}

real_val :: proc(p: ^Prover, value: f64) -> Val {
	type := ptype_of(p.types, "untyped float")
	return {term = float_term(type, value), type = type, real = value}
}

float_term :: proc(type: ^PType, value: f64) -> string {
	switch type.bits {
	case 16:
		return fmt.aprintf("((_ to_fp 5 11) #x%04x)", transmute(u16)f16(value))
	case 32:
		return fmt.aprintf("((_ to_fp 8 24) #x%08x)", transmute(u32)f32(value))
	}
	return fmt.aprintf("((_ to_fp 11 53) #x%016x)", transmute(u64)value)
}

@(private = "file")
literal :: proc(p: ^Prover, n: ^ast.Basic_Lit, want: ^PType) -> Val {
	#partial switch n.tok.kind {
	case .Integer:
		if value, ok := strconv.parse_i128(n.tok.text); ok {
			return int_val(value, ptype_of(p.types, "untyped integer"))
		}
	case .Float:
		if value, ok := strconv.parse_f64(n.tok.text); ok {
			return real_val(p, value)
		}
	case .Rune:
		if r, _, rest, err := strconv.unquote_char(n.tok.text[1:len(n.tok.text) - 1], '\''); err == nil && rest == "" {
			return int_val(i128(r), ptype_of(p.types, "untyped rune"))
		}
	case .String:
		return string_val(p, n.tok.text)
	}
	return refuse_proof(p, n, "the prover does not understand the literal `%s`", n.tok.text)
}

// Of a string that is written out only the length is known.
@(private = "file")
string_val :: proc(p: ^Prover, quoted_text: string) -> Val {
	text, _, err := strconv.unquote_string(quoted_text)
	if err != nil {
		return refuse_proof(p, nil, "the prover does not understand the string %s", quoted_text)
	}
	if text == "" {
		return {term = "(slice 0 0 0)", type = ptype_of(p.types, "string")}
	}
	return {term = fmt.aprintf("(slice %s 0 %d)", new_object(p), len(text)), type = ptype_of(p.types, "string")}
}

@(private = "file")
nil_val :: proc() -> Val {
	return {term = "nil", type = new_clone(PType{name = "untyped nil"})}
}

is_nil_val :: proc(v: Val) -> bool {
	return v.type != nil && v.type.name == "untyped nil"
}

@(private = "file")
ident_val :: proc(p: ^Prover, n: ^ast.Ident) -> Val {
	switch n.name {
	case "nil":
		return nil_val()
	case "true", "false":
		return {term = n.name, type = ptype_of(p.types, "bool")}
	}
	if _, ok := named_place(p, n); ok {
		return refuse_proof(p, n, "the prover cannot follow the address in `%s`", n.name)
	}
	if p.spec {
		if place, ok := spec_place(p, n.name); ok {
			return read_place(p, place, n)
		}
		if index, ok := contract_name(p, n.name, .Constant); ok {
			return constant_val(p, index, n)
		}
		return refuse_proof(p, n, "`%s` in a contract is not a name known here", n.name)
	}
	index := entity_at(p.c, n.pos.offset)
	if e, ok := entity(p.c, index); ok && e.kind == .Constant {
		return constant_val(p, index, n)
	}
	return read_place(p, pplace_of(p, n), n)
}

contract_name :: proc(p: ^Prover, name: string, kind: tf.Entity_Kind) -> (index: i32, ok: bool) {
	for i in p.all.by_name[name] {
		e := entity(p.c, i)
		if e.kind == kind && e.pkg == p.c.file.pkg_name {
			return i, true
		}
	}
	return -1, false
}

@(private = "file")
spec_place :: proc(p: ^Prover, name: string) -> (place: PPlace, ok: bool) {
	#reverse for n in p.names {
		if n.name == name {
			if n.entity == -1 {
				return {kind = .Value, base = n.val, type = n.val.type}, true
			}
			return var_place(p, n.entity), true
		}
	}
	if index, found := contract_name(p, name, .Variable); found {
		return var_place(p, index), true
	}
	return
}

constant_val :: proc(p: ^Prover, index: i32, node: ^ast.Node) -> Val {
	e := entity(p.c, index)
	type := e.type < 0 ? nil : ptype_of(p.types, p.c.sem.types[e.type])
	if type != nil {
		#partial switch type.kind {
		case .Int, .Untyped_Int, .Enum:
			if value, ok := strconv.parse_i128(e.value); ok {
				return int_val(value, type)
			}
		case .Bool:
			if e.value == "true" || e.value == "false" {
				return {term = e.value, type = type}
			}
		case .Float:
			if value, ok := fraction(e.value); ok {
				untyped := strings.has_prefix(type.name, "untyped")
				return untyped ? real_val(p, value) : {term = float_term(type, value), type = type}
			}
		case .Slice:
			if type.string_like {
				return string_val(p, e.value)
			}
		}
	}
	if at, known := p.all.constants[index]; known && type != nil && is_written_out(type) {
		return written_constant(p, at, type)
	}
	return refuse_proof(p, node, "the prover does not understand the constant `%s`", e.name)
}

// The compiler does not give the values of constants of these types.
@(private = "file")
is_written_out :: proc(type: ^PType) -> bool {
	return type.kind == .Struct || type.kind == .Array || type.kind == .Matrix || type.kind == .Bit_Set
}

@(private = "file")
written_constant :: proc(p: ^Prover, at: Constant_At, type: ^PType) -> Val {
	c, spec, quiet := p.c, p.spec, p.quiet
	p.c, p.spec, p.quiet = at.c, false, true
	v := convert(p, val_of(p, at.value, type), type, at.value)
	p.c, p.spec, p.quiet = c, spec, quiet
	return v
}

// The compiler writes 3.5 as "7.0/2".
@(private = "file")
fraction :: proc(s: string) -> (value: f64, ok: bool) {
	slash := strings.index_byte(s, '/')
	if slash < 0 {
		return strconv.parse_f64(s)
	}
	above := strconv.parse_f64(s[:slash]) or_return
	below := strconv.parse_f64(s[slash + 1:]) or_return
	return above / below, below != 0
}

// `.Member`, whose type comes from what it is used for.
@(private = "file")
member_val :: proc(p: ^Prover, node: ^ast.Node, name: string, want: ^PType) -> Val {
	if want != nil && want.kind == .Enum {
		if value, ok := want.members[name]; ok {
			return int_val(value, want)
		}
	}
	return refuse_proof(p, node, "the prover does not know the type of `.%s`", name)
}

// `package.NAME` and `Enum.Member`.
@(private = "file")
named_val :: proc(p: ^Prover, n: ^ast.Selector_Expr) -> (v: Val, ok: bool) {
	ident := n.expr.derived.(^ast.Ident) or_return
	if p.spec {
		index := contract_name(p, ident.name, .Type) or_return
		return member_val(p, n, n.field.name, ptype_of(p.types, entity(p.c, index).name)), true
	}
	index := entity_at(p.c, n.field.pos.offset)
	if e, found := entity(p.c, index); found && e.kind == .Constant {
		return constant_val(p, entity_at(p.c, n.field.pos.offset), n), true
	}
	base := entity(p.c, entity_at(p.c, ident.pos.offset)) or_return
	if base.kind == .Import {
		return refuse_proof(p, n, "`%s` belongs to another package", short_text(p, n)), true
	}
	if base.kind == .Type {
		return member_val(p, n, n.field.name, ptype_of(p.types, base.name)), true
	}
	return
}

// The type that an expression stands for.
type_from :: proc(p: ^Prover, e: ^ast.Expr) -> ^PType {
	return ptype_of(p.types, type_name_from(p, e))
}

type_name_from :: proc(p: ^Prover, e: ^ast.Expr) -> string {
	if e == nil {
		return ""
	}
	#partial switch n in e.derived {
	case ^ast.Paren_Expr:
		return type_name_from(p, n.expr)
	case ^ast.Ident:
		index := p.spec ? i32(-1) : entity_at(p.c, n.pos.offset)
		if p.spec {
			if n.name in p.types.known {
				return n.name
			}
			index = contract_name(p, n.name, .Type) or_else -1
		}
		found := entity(p.c, index) or_else nil
		if found == nil || found.kind != .Type || found.type < 0 {
			return ""
		}
		made_of := p.c.sem.types[found.type]
		named := found.name in p.types.written || strings.has_prefix(made_of, "struct") || strings.has_prefix(made_of, "enum")
		return named ? found.name : made_of
	case ^ast.Pointer_Type:
		inner := type_name_from(p, n.elem)
		return inner == "" ? "" : fmt.aprintf("^%s", inner)
	case ^ast.Array_Type:
		inner := type_name_from(p, n.elem)
		if inner == "" || n.tag != nil {
			return ""
		}
		if n.len == nil {
			return fmt.aprintf("[]%s", inner)
		}
		count := val_of(p, n.len)
		return count.whole ? fmt.aprintf("[%d]%s", count.value, inner) : ""
	case ^ast.Dynamic_Array_Type:
		inner := type_name_from(p, n.elem)
		return inner == "" || n.tag != nil ? "" : fmt.aprintf("[dynamic]%s", inner)
	case ^ast.Bit_Set_Type:
		return set_type_name(p, n)
	case ^ast.Matrix_Type:
		return matrix_type_name(p, n)
	}
	return ""
}

var_place :: proc(p: ^Prover, index: i32) -> PPlace {
	if place, ok := p.places[index]; ok {
		return place
	}
	type := ptype_of(p.types, entity_type(p.c, index))
	if v, ok := p.state.vars[index]; ok {
		type = v.type
		if p.all.boxed[index] {
			kind: PPlace_Kind = type.kind == .Array ? .Row : .Heap
			return {kind = kind, object = v.term, index = "0", from = type, type = type}
		}
	}
	return {kind = .Var, entity = index, from = type, type = type}
}

no_place :: proc(p: ^Prover, node: ^ast.Node, format: string, args: ..any) -> PPlace {
	v := refuse_proof(p, node, format, ..args)
	return {kind = .Value, base = v, type = v.type, from = v.type}
}

pplace_of :: proc(p: ^Prover, e: ^ast.Expr) -> PPlace {
	if p.refused != "" || p.state.dead {
		return no_place(p, e, "unreachable")
	}
	#partial switch n in e.derived {
	case ^ast.Paren_Expr:
		return pplace_of(p, n.expr)
	case ^ast.Ident:
		if p.spec {
			if place, ok := spec_place(p, n.name); ok {
				return place
			}
			return no_place(p, e, "`%s` in a contract is not a name known here", n.name)
		}
		index := entity_at(p.c, n.pos.offset)
		if found, ok := entity(p.c, index); ok && found.kind == .Constant {
			v := constant_val(p, index, n)
			return {kind = .Value, base = v, from = v.type, type = v.type}
		}
		if is_global(p, index) && p.all.boxed[index] {
			return no_place(p, e, "the address of the global `%s` is taken, so anything may change it", n.name)
		}
		return var_place(p, index)
	case ^ast.Selector_Expr:
		return field_place(p, behind_pointer(p, pplace_of(p, n.expr), n.expr), n.field.name, e)
	case ^ast.Index_Expr:
		return element_place(p, n)
	case ^ast.Matrix_Index_Expr:
		return matrix_place(p, n, behind_pointer(p, pplace_of(p, n.expr), n.expr))
	case ^ast.Deref_Expr:
		if part, ok := named_place(p, n.expr); ok {
			return part
		}
		base := val_of(p, n.expr)
		if base.type.kind != .Pointer {
			return no_place(p, e, "the prover does not understand `%s`", short_text(p, e))
		}
		return pointed(p, base, n.expr)
	}
	v := val_of(p, e)
	return {kind = .Value, base = v, from = v.type, type = v.type}
}

pointed :: proc(p: ^Prover, v: Val, node: ^ast.Node) -> PPlace {
	must(p, fmt.aprintf("(not (= (p_obj %s) 0))", v.term), node, "`%s` can be nil", short_text(p, node))
	term := name_term(p, "Ptr", v.term, "ptr")
	return {
		kind = .Heap,
		object = fmt.aprintf("(p_obj %s)", term),
		index = fmt.aprintf("(p_idx %s)", term),
		from = v.type.elem,
		type = v.type.elem,
	}
}

@(private = "file")
behind_pointer :: proc(p: ^Prover, place: PPlace, node: ^ast.Node) -> PPlace {
	if place.type == nil || place.type.kind != .Pointer {
		return place
	}
	return pointed(p, read_place(p, place, node), node)
}

@(private = "file")
field_place :: proc(p: ^Prover, base: PPlace, name: string, node: ^ast.Node) -> PPlace {
	type := base.type
	#partial switch type.kind {
	case .Struct:
		for f, i in type.fields {
			if f.name == name {
				return with_step(base, {from = type, field = i}, f.type)
			}
		}
		return used_place(p, base, name, node)
	case .Array:
		if at := strings.index_byte("xyzw", name[0]); len(name) == 1 && at >= 0 && at < type.count {
			return with_step(base, {from = type, index = fmt.aprint(at)}, type.elem)
		}
		if at := strings.index_byte("rgba", name[0]); len(name) == 1 && at >= 0 && at < type.count {
			return with_step(base, {from = type, index = fmt.aprint(at)}, type.elem)
		}
		if place, ok := swizzled(p, base, name, node); ok {
			return place
		}
	case .Unknown:
		if part := quaternion_part(p, type, name); part != nil {
			v := unknown_val(p, part, name)
			return {kind = .Value, base = v, from = part, type = part}
		}
	}
	return no_place(p, node, "the prover cannot look into `%s`", short_text(p, node))
}

// The field comes through a `using`, which the compiler does not write down. So there must be only one that fits.
@(private = "file")
used_place :: proc(p: ^Prover, base: PPlace, name: string, node: ^ast.Node) -> PPlace {
	found, count := 0, 0
	for f, i in base.type.fields {
		inner := f.type.kind == .Pointer ? f.type.elem : f.type
		for g in inner.fields {
			if g.name == name {
				found = i
				count += 1
			}
		}
	}
	if count != 1 {
		return no_place(p, node, "the prover cannot find the field `%s`", name)
	}
	step := with_step(base, {from = base.type, field = found}, base.type.fields[found].type)
	return field_place(p, behind_pointer(p, step, node), name, node)
}

@(private = "file")
element_place :: proc(p: ^Prover, n: ^ast.Index_Expr) -> PPlace {
	base := behind_pointer(p, pplace_of(p, n.expr), n.expr)
	#partial switch base.type.kind {
	case .Array:
		index := val_of(p, n.index, base.type.index)
		if !is_whole_type(index.type) && base.type.index == nil {
			return no_place(p, n, "the index `%s` is not an integer", short_text(p, n.index))
		}
		if !(index.whole && index.value >= 0 && index.value < i128(base.type.count)) {
			must(
				p, fmt.aprintf("(and (<= 0 %s) (< %s %d))", index.term, index.term, base.type.count), n.index,
				"index `%s` can be out of range, `%s` has %d elements", short_text(p, n.index), short_text(p, n.expr), base.type.count,
			)
		}
		note_use(p, "0", n.index)
		if base.kind == .Row && len(base.path) == 0 {
			return {kind = .Heap, object = base.object, index = index.term, from = base.type.elem, type = base.type.elem}
		}
		return with_step(base, {from = base.type, index = index.term}, base.type.elem)
	case .Slice:
		s := read_place(p, base, n.expr)
		s.term = name_term(p, "Slice", s.term, "slice")
		index := val_of(p, n.index)
		if !is_whole_type(index.type) {
			return no_place(p, n, "the index `%s` is not an integer", short_text(p, n.index))
		}
		must(
			p, fmt.aprintf("(and (<= 0 %s) (< %s (s_len %s)))", index.term, index.term, s.term), n.index,
			"index `%s` can be out of range of `%s`", short_text(p, n.index), short_text(p, n.expr),
		)
		at := s.type.dynamic_array ? index.term : fmt.aprintf("(+ (s_off %s) %s)", s.term, index.term)
		note_use(p, s.type.dynamic_array ? "0" : fmt.aprintf("(s_off %s)", s.term), n.index)
		return {kind = .Heap, object = fmt.aprintf("(s_obj %s)", s.term), index = at, from = s.type.elem, type = s.type.elem}
	}
	return no_place(p, n, "the prover cannot index `%s`", short_text(p, n.expr))
}

is_whole_type :: proc(type: ^PType) -> bool {
	return type != nil && (type.kind == .Int || type.kind == .Untyped_Int)
}

@(private = "file")
slice_val :: proc(p: ^Prover, n: ^ast.Slice_Expr) -> Val {
	base := pplace_of(p, n.expr)
	object, offset, length: string
	type := base.type
	switch {
	case base.kind == .Row && len(base.path) == 0:
		object, offset, length = base.object, "0", fmt.aprint(type.count)
		type = ptype_of(p.types, fmt.aprintf("[]%s", type.elem.name))
	case type.kind == .Slice:
		s := name_term(p, "Slice", read_place(p, base, n.expr).term, "slice")
		object, offset, length = fmt.aprintf("(s_obj %s)", s), fmt.aprintf("(s_off %s)", s), fmt.aprintf("(s_len %s)", s)
		if type.dynamic_array {
			type, offset = ptype_of(p.types, fmt.aprintf("[]%s", type.elem.name)), "0"
		}
	case:
		return refuse_proof(p, n, "the prover cannot slice `%s`", short_text(p, n.expr))
	}
	low, high := "0", length
	if n.low != nil {
		low = val_of(p, n.low).term
	}
	if n.high != nil {
		high = val_of(p, n.high).term
	}
	if n.low != nil || n.high != nil {
		must(p, fmt.aprintf("(<= 0 %s %s %s)", low, high, length), n, "the range of `%s` can be wrong", short_text(p, n))
	}
	if low == "0" {
		return {term = name_term(p, "Slice", fmt.aprintf("(slice %s %s %s)", object, offset, high), "slice"), type = type}
	}
	start := offset == "0" ? low : fmt.aprintf("(+ %s %s)", offset, low)
	return {term = name_term(p, "Slice", fmt.aprintf("(slice %s %s (- %s %s))", object, start, high, low), "slice"), type = type}
}

address_val :: proc(p: ^Prover, place: PPlace, node: ^ast.Node) -> Val {
	if place.kind != .Heap || len(place.path) > 0 {
		return refuse_proof(p, node, "the prover cannot follow the address `%s`", short_text(p, node))
	}
	type := ptype_of(p.types, fmt.aprintf("^%s", place.type.name))
	return {term = name_term(p, "Ptr", fmt.aprintf("(ptr %s %s)", place.object, place.index), "ptr"), type = type}
}

@(private = "file")
unary_val :: proc(p: ^Prover, n: ^ast.Unary_Expr, want: ^PType) -> Val {
	if n.op.kind == .And {
		return address_val(p, pplace_of(p, n.expr), n)
	}
	v := val_of(p, n.expr, want)
	#partial switch v.type.kind {
	case .Bool:
		if n.op.kind == .Not {
			return {term = negated(v.term), type = v.type}
		}
	case .Int, .Untyped_Int:
		#partial switch n.op.kind {
		case .Add:
			return v
		case .Sub:
			return v.whole ? known_int(p, -v.value, v.type, n) : in_range(p, {term = fmt.aprintf("(- %s)", v.term), type = v.type}, n, "-")
		case .Xor:
			if v.type.kind == .Int && !v.type.signed {
				return {term = fmt.aprintf("(- %s %s)", power_minus_one(v.type.bits), v.term), type = v.type, bits = other_bits(v)}
			}
			return v.whole ? int_val(~v.value, v.type) : {bits = other_bits(v), term = fmt.aprintf("(- (- %s) 1)", v.term), type = v.type}
		}
	case .Float:
		if real, ok := v.real.?; ok && n.op.kind == .Sub {
			return real_val(p, -real)
		}
		if n.op.kind == .Add {
			return v
		}
		if n.op.kind == .Sub {
			return {term = fmt.aprintf("(fp.neg %s)", v.term), type = v.type}
		}
	case .Array:
		if n.op.kind == .Sub {
			return each_element(p, .Sub, {}, v, n)
		}
	case .Matrix:
		if n.op.kind == .Sub {
			return unknown_val(p, v.type, "matrix")
		}
	case .Bit_Set:
		if n.op.kind == .Xor {
			return set_complement(p, v, n)
		}
	case .Unknown:
		if n.op.kind == .Sub && v.type.inexact {
			return unknown_val(p, v.type, "inexact")
		}
	}
	return refuse_proof(p, n, "the prover does not understand `%s`", short_text(p, n))
}

// Whether the author said that this line may wrap around.
@(private = "file")
may_wrap :: proc(p: ^Prover, node: ^ast.Node) -> bool {
	line := node.pos.line
	if p.frame != nil && p.frame.info.wraps {
		return true
	}
	for at in ([]int{line, line - 1}) {
		if strings.has_prefix(comment_at(p.all, p.c, at), WRAPS_MARK) {
			return true
		}
	}
	return false
}

wrapped :: proc(term: string, type: ^PType) -> string {
	whole := power_text(type.bits)
	if !type.signed {
		return fmt.aprintf("(mod %s %s)", term, whole)
	}
	half := power_text(type.bits - 1)
	return fmt.aprintf("(- (mod (+ %s %s) %s) %s)", term, half, whole, half)
}

// The result of integer arithmetic, which has to fit in its type.
in_range :: proc(p: ^Prover, v: Val, node: ^ast.Node, what: string) -> Val {
	if p.spec || v.whole || v.type.kind != .Int {
		return p.spec && !v.whole ? {term = v.term, type = ptype_of(p.types, "untyped integer"), zeros = v.zeros} : v
	}
	n := v
	if may_wrap(p, node) {
		n.term = name_term(p, "Int", wrapped(v.term, v.type), "wrapped")
		return n
	}
	n.term = name_term(p, "Int", v.term, "sum")
	must(p, in_type(v.type, n.term, "0"), node, "`%s` may not fit in %s", short_text(p, node), v.type.name)
	return n
}

// Whether a known number fits in the integer type.
@(private = "file")
number_fits :: proc(value: i128, type: ^PType) -> bool {
	if !type.signed {
		return value >= 0 && (type.bits >= 127 || value < 1 << type.bits)
	}
	return type.bits >= 128 || value >= -(1 << (type.bits - 1)) && value < 1 << (type.bits - 1)
}

// What is left of a known number in the low bits of the type.
@(private = "file")
cut_number :: proc(value: i128, type: ^PType) -> Val {
	if number_fits(value, type) {
		return int_val(value, type)
	}
	if type.bits >= 127 {
		return {term = wrapped(int_text(value), type), type = type}
	}
	low := value & (1 << type.bits - 1)
	if type.signed && low >= 1 << (type.bits - 1) {
		low -= 1 << type.bits
	}
	return int_val(low, type)
}

// The known result of integer arithmetic, which has to fit as well.
@(private = "file")
known_int :: proc(p: ^Prover, value: i128, type: ^PType, node: ^ast.Node) -> Val {
	if p.spec || type.kind != .Int || number_fits(value, type) {
		return int_val(value, type)
	}
	if !may_wrap(p, node) {
		must(p, "false", node, "`%s` does not fit in %s", short_text(p, node), type.name)
	}
	return cut_number(value, type)
}

convert :: proc(p: ^Prover, v: Val, type: ^PType, node: ^ast.Node) -> Val {
	if v.type == type || type == nil || v.type == nil || p.refused != "" {
		return v
	}
	n := v
	n.type = type
	switch {
	case is_nil_val(v):
		zero, ok := zero_of(type)
		if !ok {
			return refuse_proof(p, node, "the prover does not know nil of the type `%s`", type.name)
		}
		return {term = zero, type = type}
	case type.kind == .Float && strings.has_prefix(type.name, "untyped") && (v.whole || v.real != nil):
		return real_val(p, v.real.? or_else f64(v.value))
	case type.kind == .Float && is_whole_type(v.type) && v.whole:
		return {term = float_term(type, f64(v.value)), type = type}
	case type.kind == .Float && v.real != nil:
		return {term = float_term(type, v.real.?), type = type}
	case is_whole_type(type) && v.real != nil:
		return int_val(i128(v.real.?), type)
	case type.kind == .Array && v.type.kind != .Array:
		inner := convert(p, v, type.elem, node)
		return {term = fmt.aprintf("((as const %s) %s)", type.sort, inner.term), type = type}
	case type.kind == .Slice && v.type.kind == .Slice && type.elem != v.type.elem:
	case type.kind == .Pointer && v.type.kind == .Pointer && type.elem != v.type.elem:
	case type.kind == .Unknown && type.name != v.type.name:
	case type.sort == v.type.sort && same_shape(type, v.type):
		return n
	}
	return refuse_proof(p, node, "the prover cannot turn a value of type `%s` into `%s`", v.type.name, type.name)
}

// A value under a condition: what is asked while it is worked out is asked on that path only.
eval_if :: proc(p: ^Prover, cond: string, e: ^ast.Expr, want: ^PType) -> Val {
	if p.spec || cond == "true" {
		return val_of(p, e, want)
	}
	before := copy_pstate(p.state)
	narrow(p, cond)
	v := val_of(p, e, want)
	if !calls_something(e) {
		p.state.pc, p.state.dead = before.pc, before.dead
		return v
	}
	if p.state.dead {
		p.state = before
		return v
	}
	taken := p.state
	p.state = before
	narrow(p, negated(cond))
	p.state = join_pstates(p, {taken, p.state})
	return v
}

@(private = "file")
either_val :: proc(p: ^Prover, n: ^ast.Ternary_If_Expr, want: ^PType) -> Val {
	cond := val_of(p, n.cond)
	x := eval_if(p, cond.term, n.x, want)
	y := eval_if(p, negated(cond.term), n.y, want != nil ? want : x.type)
	if cond.term == "true" || cond.term == "false" {
		v := cond.term == "true" ? x : y
		if want == nil && is_untyped(v) && !p.spec {
			return refuse_proof(p, n, "the prover does not know the type of `%s`", short_text(p, n))
		}
		return want != nil ? convert(p, v, want, n) : v
	}
	x, y = same_type(p, x, y, n)
	if want != nil && (x.whole || x.real != nil) {
		x, y = convert(p, x, want, n), convert(p, y, want, n)
	}
	return {
		term = name_term(p, x.type.sort, fmt.aprintf("(ite %s %s %s)", cond.term, x.term, y.term)),
		type = x.type,
		zeros = min(x.zeros, y.zeros),
	}
}

is_untyped :: proc(v: Val) -> bool {
	return is_nil_val(v) || v.real != nil || v.type.kind == .Untyped_Int
}

same_type :: proc(p: ^Prover, a, b: Val, node: ^ast.Node) -> (x, y: Val) {
	if a.type == b.type || p.refused != "" {
		return a, b
	}
	if p.spec && is_whole_type(a.type) && is_whole_type(b.type) {
		return a, b
	}
	if is_untyped(a) && !(is_untyped(b) && b.type.kind == .Untyped_Int) {
		return convert(p, a, b.type, node), b
	}
	if is_untyped(b) {
		return a, convert(p, b, a.type, node)
	}
	if a.type.kind == .Array && b.type.kind != .Array {
		return a, convert(p, b, a.type, node)
	}
	if b.type.kind == .Array && a.type.kind != .Array {
		return convert(p, a, b.type, node), b
	}
	return a, convert(p, b, a.type, node)
}

@(private = "file")
binary_val :: proc(p: ^Prover, n: ^ast.Binary_Expr, want: ^PType) -> Val {
	bool_type := ptype_of(p.types, "bool")
	#partial switch n.op.kind {
	case .Cmp_And, .Cmp_Or:
		a := val_of(p, n.left)
		both := n.op.kind == .Cmp_And
		if a.term == (both ? "false" : "true") {
			return {term = a.term, type = bool_type}
		}
		b := eval_if(p, both ? a.term : negated(a.term), n.right, nil)
		if b.type.kind != .Bool {
			b.term = "false" // the right side never comes to an end
		}
		return {term = name_term(p, "Bool", fmt.aprintf("(%s %s %s)", both ? "and" : "or", a.term, b.term), "cond"), type = bool_type}
	case .Shl, .Shr:
		shifted := val_of(p, n.left, want)
		if want != nil && want.kind == .Int && shifted.type.kind == .Untyped_Int {
			shifted = convert(p, shifted, want, n)
		}
		return shift_val(p, n.op.kind, shifted, val_of(p, n.right), n)
	case .In, .Not_In:
		return membership(p, n)
	}
	compares := false
	#partial switch n.op.kind {
	case .Cmp_Eq, .Not_Eq, .Lt, .Lt_Eq, .Gt, .Gt_Eq:
		compares = true
	}
	inner := compares ? nil : want
	a, b: Val
	if is_shifted_literal(n.left) && inner == nil {
		b = val_of(p, n.right)
		a = val_of(p, n.left, b.type)
	} else if compares && gets_its_type(n.left) {
		b = val_of(p, n.right)
		a = val_of(p, n.left, b.type)
	} else {
		a = val_of(p, n.left, inner)
		b = val_of(p, n.right, compares || inner == nil ? a.type : inner)
	}
	if !compares && (is_matrix(a) || is_matrix(b)) {
		return matrix_arith(p, n.op.kind, a, b, n)
	}
	a, b = same_type(p, a, b, n)
	if compares {
		return {term = compare_terms(p, n.op.kind, a, b, n), type = bool_type}
	}
	return arith(p, n.op.kind, a, b, n)
}

// `.Member` and `{.Member}` have the type of what they are compared with.
@(private = "file")
gets_its_type :: proc(e: ^ast.Expr) -> bool {
	#partial switch n in ast.unparen_expr(e).derived {
	case ^ast.Implicit_Selector_Expr:
		return true
	case ^ast.Comp_Lit:
		return n.type == nil
	}
	return false
}

// `1 << n` has the type of what it is used with.
@(private = "file")
is_shifted_literal :: proc(e: ^ast.Expr) -> bool {
	shift, ok := ast.unparen_expr(e).derived.(^ast.Binary_Expr)
	if !ok || shift.op.kind != .Shl && shift.op.kind != .Shr {
		return false
	}
	_, literal := ast.unparen_expr(shift.left).derived.(^ast.Basic_Lit)
	return literal
}

compare_terms :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val, node: ^ast.Node) -> string {
	if is_nil_val(b) || is_nil_val(a) || p.refused != "" {
		return "false"
	}
	#partial switch op {
	case .Cmp_Eq:
		return equality(p, a, b, node)
	case .Not_Eq:
		return negated(equality(p, a, b, node))
	}
	#partial switch a.type.kind {
	case .Int, .Untyped_Int, .Enum:
		symbol := op == .Lt ? "<" : op == .Lt_Eq ? "<=" : op == .Gt ? ">" : ">="
		return fmt.aprintf("(%s %s %s)", symbol, a.term, b.term)
	case .Float:
		symbol := op == .Lt ? "fp.lt" : op == .Lt_Eq ? "fp.leq" : op == .Gt ? "fp.gt" : "fp.geq"
		return fmt.aprintf("(%s %s %s)", symbol, a.term, b.term)
	case .Bit_Set:
		return compare_sets(op, a, b)
	}
	return refuse_proof(p, node, "the prover cannot compare values of type `%s`", a.type.name).term
}

@(private = "file")
equality :: proc(p: ^Prover, a, b: Val, node: ^ast.Node) -> string {
	if b.whole && b.value == 0 && a.bits.kind == .Test {
		return negated(a.bits.of)
	}
	#partial switch a.type.kind {
	case .Slice:
		zero := "(slice 0 0 0)"
		if b.term == zero || a.term == zero {
			other := b.term == zero ? a.term : b.term
			if a.type.string_like {
				return fmt.aprintf("(= (s_len %s) 0)", other)
			}
			return fmt.aprintf("(= (s_obj %s) 0)", other)
		}
		if !a.type.string_like || p.spec {
			break
		}
		// What strings hold is not followed, only that equal ones are equally long.
		same := unknown_term(p, "Bool", "same")
		fact(p, fmt.aprintf("(=> %s (= (s_len %s) (s_len %s)))", same, a.term, b.term))
		fact(p, fmt.aprintf("(=> (= %s %s) %s)", a.term, b.term, same))
		return same
	case .Pointer:
		if b.term == "(ptr 0 0)" {
			return fmt.aprintf("(= (p_obj %s) 0)", a.term)
		}
		if a.term == "(ptr 0 0)" {
			return fmt.aprintf("(= (p_obj %s) 0)", b.term)
		}
		return fmt.aprintf("(= %s %s)", a.term, b.term)
	case .Unknown, .Struct, .Array, .Matrix:
		if !comparable(a.type) {
			break
		}
		return equal_terms(a.type, a.term, b.term)
	case:
		return equal_terms(a.type, a.term, b.term)
	}
	return refuse_proof(p, node, "the prover cannot compare values of type `%s`", a.type.name).term
}

@(private = "file")
comparable :: proc(type: ^PType) -> bool {
	#partial switch type.kind {
	case .Unknown, .Slice, .Matrix:
		return false
	case .Array:
		return comparable(type.elem)
	case .Struct:
		for f in type.fields {
			if !comparable(f.type) {
				return false
			}
		}
	}
	return true
}

arith :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val, node: ^ast.Node) -> Val {
	if p.refused != "" {
		return a
	}
	#partial switch a.type.kind {
	case .Bool:
		#partial switch op {
		case .And, .Or, .Xor:
			return {term = fmt.aprintf("(%s %s %s)", op == .And ? "and" : op == .Or ? "or" : "xor", a.term, b.term), type = a.type}
		}
	case .Int, .Untyped_Int:
		return int_arith(p, op, a, b, node)
	case .Float:
		return float_arith(p, op, a, b, node)
	case .Array:
		return each_element(p, op, a, b, node)
	case .Bit_Set:
		return set_arith(p, op, a, b, node)
	case .Unknown:
		if a.type.inexact && a.type == b.type {
			#partial switch op {
			case .Add, .Sub, .Mul, .Quo:
				return unknown_val(p, a.type, "inexact")
			}
		}
	}
	return refuse_proof(p, node, "the prover does not know this arithmetic on `%s`", a.type.name)
}

MOST_SPELLED_OUT :: 16

// Arithmetic on whole arrays. Without `a` it is the sign that changes.
@(private = "file")
each_element :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val, node: ^ast.Node) -> Val {
	type := b.type
	zero, ok := zero_of(type)
	if !ok || type.count > MOST_SPELLED_OUT {
		return refuse_proof(p, node, "the prover does not do arithmetic on `%s`", type.name)
	}
	term := zero
	for i in 0 ..< type.count {
		x := Val{term = fmt.aprintf("(select %s %d)", a.term, i), type = type.elem}
		y := settled(p, {term = fmt.aprintf("(select %s %d)", b.term, i), type = type.elem})
		if a.type == nil {
			x = {term = zero_of(type.elem) or_else "0", type = type.elem}
			if type.elem.kind == .Float {
				x.term = float_term(type.elem, -0.0)
			}
		} else {
			settled(p, x)
		}
		term = fmt.aprintf("(store %s %d %s)", term, i, arith(p, op, x, y, node).term)
	}
	return {term = name_term(p, type.sort, term, "array"), type = type}
}

@(private = "file")
float_arith :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val, node: ^ast.Node) -> Val {
	x, x_known := a.real.?
	y, y_known := b.real.?
	symbol: string
	#partial switch op {
	case .Add:
		symbol = "fp.add"
		x += y
	case .Sub:
		symbol = "fp.sub"
		x -= y
	case .Mul:
		symbol = "fp.mul"
		x *= y
	case .Quo:
		symbol = "fp.div"
		x /= y
	case:
		return refuse_proof(p, node, "the prover does not know this arithmetic on `%s`", a.type.name)
	}
	if x_known && y_known {
		return real_val(p, x)
	}
	return {term = name_term(p, a.type.sort, fmt.aprintf("(%s RNE %s %s)", symbol, a.term, b.term), "float"), type = a.type}
}

@(private = "file")
int_arith :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val, node: ^ast.Node) -> Val {
	type := a.type
	if p.spec && a.type != b.type {
		type = ptype_of(p.types, "untyped integer")
	}
	if a.whole && b.whole {
		if value, ok := fold(op, a.value, b.value); ok {
			return known_int(p, value, type, node)
		}
	}
	x, y := a.term, b.term
	#partial switch op {
	case .Add:
		return in_range(p, {term = fmt.aprintf("(+ %s %s)", x, y), type = type, zeros = min(a.zeros, b.zeros)}, node, "+")
	case .Sub:
		return in_range(p, {term = fmt.aprintf("(- %s %s)", x, y), type = type, zeros = min(a.zeros, b.zeros)}, node, "-")
	case .Mul:
		return in_range(p, {term = fmt.aprintf("(* %s %s)", x, y), type = type, zeros = max(a.zeros, b.zeros)}, node, "*")
	case .Quo, .Mod, .Mod_Mod:
		if !(b.whole && b.value != 0) {
			must(p, fmt.aprintf("(not (= %s 0))", y), node, "`%s` can divide by zero", short_text(p, node))
		}
		return quotient(p, op, a, b, type, node)
	case .And, .Or, .Xor, .And_Not:
		return bits_val(p, op, a, b, type)
	}
	return refuse_proof(p, node, "the prover does not know the arithmetic in `%s`", short_text(p, node))
}

@(private = "file")
quotient :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val, type: ^PType, node: ^ast.Node) -> Val {
	plain := type.kind == .Int && !type.signed
	#partial switch op {
	case .Quo:
		v := Val{term = fmt.aprintf(plain ? "(div %s %s)" : "(tdiv %s %s)", a.term, b.term), type = type}
		if plain || b.whole && b.value != -1 {
			v.term = name_term(p, "Int", v.term, "quotient")
			return v
		}
		return in_range(p, v, node, "/")
	case .Mod:
		return {term = name_term(p, "Int", fmt.aprintf(plain ? "(mod %s %s)" : "(trem %s %s)", a.term, b.term), "rest"), type = type}
	}
	return {term = name_term(p, "Int", fmt.aprintf(plain ? "(mod %s %s)" : "(fmod %s %s)", a.term, b.term), "rest"), type = type}
}

@(private = "file")
fold :: proc(op: tokenizer.Token_Kind, a, b: i128) -> (value: i128, ok: bool) {
	over: bool
	#partial switch op {
	case .Add:
		value, over = bits.overflowing_add(a, b)
	case .Sub:
		value, over = bits.overflowing_sub(a, b)
	case .Mul:
		if abs(a) > 1 << 62 || abs(b) > 1 << 62 {
			return 0, false
		}
		value = a * b
	case .Quo:
		return b == 0 || b == -1 ? 0 : a / b, b != 0 && b != -1
	case .Mod:
		return b == 0 || b == -1 ? 0 : a % b, b != 0 && b != -1
	case .Mod_Mod:
		return b == 0 || b == -1 ? 0 : a %% b, b != 0 && b != -1
	case .And:
		value = a & b
	case .Or:
		value = a | b
	case .Xor:
		value = a ~ b
	case .And_Not:
		value = a &~ b
	case:
		return 0, false
	}
	return value, !over
}

/*
`&` of a number and a mask that is known is arithmetic: each run of ones in the mask cuts a piece out. Of two unknown
numbers little is known. The other three follow from `&`.
*/
@(private = "file")
bits_val :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val, type: ^PType) -> Val {
	if a.bits.kind == .One || a.bits.kind == .Others && op == .And {
		if op != .And_Not && b.bits.kind != .One {
			return one_bit_val(p, op, b, a, type)
		}
	}
	if b.bits.kind == .One || b.bits.kind == .Others && op == .And {
		return one_bit_val(p, op, a, b, type)
	}
	both: string
	note: Bit_Note
	switch {
	case a.term == b.term:
		both = a.term
	case b.whole:
		both = masked_by(a.term, b.value)
		if a.bits.kind == .Shifted && b.value == 1 && op == .And {
			test := fmt.aprintf("(bit %s %s)", a.bits.of, a.bits.number)
			note = {kind = .Test, of = test}
			both = name_term(p, "Int", both, "bits")
			fact(p, fmt.aprintf("(= %s (ite %s 1 0))", both, test))
		}
	case a.whole:
		both = masked_by(b.term, a.value)
	case:
		both = name_term(p, "Int", fmt.aprintf("(band %s %s)", a.term, b.term), "bits")
		x, y := a.term, b.term
		fact(p, fmt.aprintf("(=> (<= 0 %s) (<= 0 %s %s))", x, both, x))
		fact(p, fmt.aprintf("(=> (<= 0 %s) (<= 0 %s %s))", y, both, y))
		fact(p, fmt.aprintf("(=> (and (< %s 0) (< %s 0)) (<= %s (ite (< %s %s) %s %s)))", x, y, both, x, y, x, y))
		if a.zeros > 0 {
			fact(p, fmt.aprintf("(=> (and (<= 0 %s) (< %s %s)) (= %s 0))", y, y, power_text(a.zeros), both))
		}
		if b.zeros > 0 {
			fact(p, fmt.aprintf("(=> (and (<= 0 %s) (< %s %s)) (= %s 0))", x, x, power_text(b.zeros), both))
		}
	}
	term := both
	zeros := max(a.zeros, b.zeros)
	#partial switch op {
	case .Or:
		term = fmt.aprintf("(- (+ %s %s) %s)", a.term, b.term, both)
		zeros = min(a.zeros, b.zeros)
	case .Xor:
		term = fmt.aprintf("(- (+ %s %s) (* 2 %s))", a.term, b.term, both)
		zeros = min(a.zeros, b.zeros)
	case .And_Not:
		term = fmt.aprintf("(- %s %s)", a.term, both)
		zeros = a.zeros
	}
	return settled(p, {term = name_term(p, "Int", term, "bits"), type = type, zeros = zeros, bits = note})
}

@(private = "file")
other_bits :: proc(v: Val) -> Bit_Note {
	return v.bits.kind == .One ? {kind = .Others, number = v.bits.number, of = v.term} : {}
}

/*
Sets, clears, flips or reads the bit whose number is only known when the program runs. `(bit x n)` stands for bit n of
x. Of a changed number is said how each of its bits follows from those of the old one.
*/
@(private = "file")
one_bit_val :: proc(p: ^Prover, op: tokenizer.Token_Kind, x, one: Val, type: ^PType) -> Val {
	clears := one.bits.kind == .Others || op == .And_Not
	power, number := one.bits.kind == .Others ? one.bits.of : one.term, one.bits.number
	exists := fmt.aprintf("(<= 0 %s %d)", number, type.bits - 1)
	test := fmt.aprintf("(and %s (bit %s %s))", exists, x.term, number)
	both := name_term(p, "Int", fmt.aprintf("(ite %s %s 0)", test, power), "bits")
	if len(p.bound) == 0 {
		fact(p, fmt.aprintf("(=> (and %s (<= 0 %s) (< %s %s)) (not (bit %s %s)))", exists, x.term, x.term, power, x.term, number))
	}
	term, now: string
	switch {
	case op == .And && !clears:
		return settled(p, {term = both, type = type, bits = {kind = .Test, of = test}})
	case clears:
		term, now = fmt.aprintf("(- %s %s)", x.term, both), "(and (bit %s n) (not (= n %s)))"
	case op == .Or:
		term, now = fmt.aprintf("(- (+ %s %s) %s)", x.term, power, both), "(or (bit %s n) (= n %s))"
	case:
		term, now = fmt.aprintf("(- (+ %s %s) (* 2 %s))", x.term, power, both), "(xor (bit %s n) (= n %s))"
	}
	if len(p.bound) > 0 {
		return settled(p, {term = term, type = type})
	}
	changed := unknown_term(p, "Int", "bits")
	fact(p, fmt.aprintf("(= %s %s)", changed, term))
	now = fmt.aprintf(now, x.term, number)
	fact(p, fmt.aprintf("(forall ((n Int)) (! (=> (<= 0 n %d) (= (bit %s n) %s)) :pattern ((bit %s n))))", type.bits - 1, changed, now, changed))
	return settled(p, {term = changed, type = type})
}

@(private = "file")
masked_by :: proc(term: string, mask: i128) -> string {
	return mask >= 0 ? masked(term, u128(mask)) : fmt.aprintf("(- %s %s)", term, masked(term, u128(~mask)))
}

@(private = "file")
masked :: proc(term: string, mask: u128) -> string {
	b := strings.builder_make()
	pieces := 0
	for low: uint = 0; low < 128; {
		if mask >> low & 1 == 0 {
			low += 1
			continue
		}
		high := low
		for high < 128 && mask >> high & 1 == 1 {
			high += 1
		}
		piece := term
		if low > 0 {
			piece = fmt.aprintf("(div %s %s)", term, power_text(low))
		}
		fmt.sbprintf(&b, " (* %s (mod %s %s))", power_text(low), piece, power_text(high - low))
		pieces += 1
		low = high
	}
	if pieces == 0 {
		return "0"
	}
	return fmt.aprintf("(+ 0%s)", strings.to_string(b))
}

shift_val :: proc(p: ^Prover, op: tokenizer.Token_Kind, a, b: Val, node: ^ast.Node) -> Val {
	if p.refused != "" || !is_whole_type(a.type) || !is_whole_type(b.type) {
		return refuse_proof(p, node, "the prover does not know the shift `%s`", short_text(p, node))
	}
	if a.whole && b.whole && b.value >= 0 && b.value < 64 && abs(a.value) < 1 << 62 {
		value := op == .Shl ? a.value << uint(b.value) : a.value >> uint(b.value)
		return a.type.kind == .Int ? cut_number(value, a.type) : int_val(value, a.type)
	}
	if !b.whole && a.type.kind != .Int {
		return refuse_proof(p, node, "the prover needs to know the type of what is shifted in `%s`", short_text(p, node))
	}
	by := b.whole ? power_text(uint(clamp(b.value, 0, 128))) : fmt.aprintf("(pow2_%d %s)", a.type.bits, b.term)
	if op == .Shr {
		note := Bit_Note{kind = .Shifted, of = a.term, number = b.term}
		return {term = name_term(p, "Int", fmt.aprintf("(div %s %s)", a.term, by), "shifted"), type = a.type, bits = note}
	}
	term := fmt.aprintf("(* %s %s)", a.term, by)
	if a.type.kind == .Int {
		term = wrapped(term, a.type)
	}
	if a.whole && a.value == 1 && !b.whole {
		note := Bit_Note{kind = .One, number = b.term}
		return {term = name_term(p, "Int", term, "shifted"), type = a.type, bits = note}
	}
	return {term = name_term(p, "Int", term, "shifted"), type = a.type, zeros = b.whole ? uint(clamp(b.value, 0, 128)) : 0}
}

cast_val :: proc(p: ^Prover, v: Val, type: ^PType, node: ^ast.Node) -> Val {
	if p.refused != "" {
		return v
	}
	from := v.type
	#partial switch type.kind {
	case .Int, .Enum:
		if from.kind == .Float && v.real == nil {
			return float_to_int(p, v, type, node)
		}
		if from.kind == .Bool {
			return {term = fmt.aprintf("(ite %s 1 0)", v.term), type = type}
		}
		if from.kind != .Int && from.kind != .Untyped_Int && from.kind != .Enum || v.type.kind == .Untyped_Int || p.spec {
			return convert(p, v, type, node)
		}
		return int_to_int(p, v, type, node)
	case .Float:
		// Known numbers above this would be rounded twice.
		if v.whole && (abs(v.value) <= 1 << 53 || from.kind == .Untyped_Int) || v.real != nil {
			return convert(p, v, type, node)
		}
		if from.kind == .Float {
			if type.sort == from.sort {
				return convert(p, v, type, node)
			}
			return {term = fmt.aprintf("(%s RNE %s)", to_float(type), v.term), type = type}
		}
		if from.kind == .Int || from.kind == .Untyped_Int || from.kind == .Enum {
			return int_to_float(p, v, type)
		}
	case:
		return convert(p, v, type, node)
	}
	return refuse_proof(p, node, "the prover cannot turn a value of type `%s` into `%s`", from.name, type.name)
}

@(private = "file")
to_float :: proc(type: ^PType) -> string {
	return type.bits == 16 ? "(_ to_fp 5 11)" : type.bits == 32 ? "(_ to_fp 8 24)" : "(_ to_fp 11 53)"
}

@(private = "file")
int_to_int :: proc(p: ^Prover, v: Val, type: ^PType, node: ^ast.Node) -> Val {
	from := v.type
	n := v
	n.type, n.bits = type, {}
	if v.whole && type.kind == .Int {
		return !from.signed && from.kind == .Int ? cut_number(v.value, type) : known_int(p, v.value, type, node)
	}
	if type.kind == .Enum {
		must(p, in_type(type, v.term, "0"), node, "`%s` may be no member of %s", short_text(p, node), type.name)
		return n
	}
	fits := from.signed == type.signed && from.bits <= type.bits || !from.signed && from.bits < type.bits
	switch {
	case fits:
	case !from.signed && from.kind == .Int || may_wrap(p, node):
		// Cutting an unsigned number to its low bits is how bits are taken apart, so it is no mistake.
		n.term = name_term(p, "Int", wrapped(v.term, type), "cut")
	case:
		n.term = name_term(p, "Int", v.term)
		must(p, in_type(type, n.term, "0"), node, "`%s` may not fit in %s", short_text(p, node), type.name)
	}
	return n
}

// The solver is slow at exact conversions, so only the plain facts about them are given.
@(private = "file")
int_to_float :: proc(p: ^Prover, v: Val, type: ^PType) -> Val {
	n := Val{term = name_term(p, type.sort, fmt.aprintf("(to_f%d %s)", type.bits, v.term), "float"), type = type}
	zero := zero_of(type) or_else ""
	fact(p, fmt.aprintf("(not (fp.isNaN %s))", n.term))
	switch type.bits { // Large numbers are rounded to infinity.
	case 16:
		fact(p, fmt.aprintf("(=> (<= (- 65504) %s 65504) (not (fp.isInfinite %s)))", v.term, n.term))
	case 32:
		fact(p, fmt.aprintf("(=> (< %s %s) (not (fp.isInfinite %s)))", v.term, power_text(127), n.term))
	case:
		fact(p, fmt.aprintf("(not (fp.isInfinite %s))", n.term))
	}
	fact(p, fmt.aprintf("(= (<= 0 %s) (fp.geq %s %s))", v.term, n.term, zero))
	fact(p, fmt.aprintf("(= (= 0 %s) (fp.isZero %s))", v.term, n.term))
	for limit in ([]f64{1, 255, 65535, 4294967295, 9223372036854775807}) {
		top := float_term(type, limit)
		fact(p, fmt.aprintf("(=> (<= %s %s) (fp.leq %s %s))", v.term, int_text(i128(u64(limit))), n.term, top))
		fact(p, fmt.aprintf("(=> (>= %s %s) (fp.geq %s %s))", v.term, int_text(i128(u64(limit))), n.term, top))
	}
	return n
}

@(private = "file")
float_to_int :: proc(p: ^Prover, v: Val, type: ^PType, node: ^ast.Node) -> Val {
	if type.kind != .Int {
		return refuse_proof(p, node, "the prover cannot turn a float into `%s`", type.name)
	}
	x := name_term(p, v.type.sort, v.term, "float")
	// One past the largest value is a power of two, which floats have exactly. So is the smallest value.
	exponent := type.signed ? type.bits - 1 : type.bits
	top := float_term(v.type, power_real(exponent))
	low := type.signed ? fmt.aprintf("(fp.geq %s %s)", x, float_term(v.type, -power_real(exponent))) : fmt.aprintf("(fp.gt %s %s)", x, float_term(v.type, -1))
	must(p, fmt.aprintf("(and %s (fp.lt %s %s))", low, x, top), node, "`%s` may not fit in %s, or be no number", short_text(p, node), type.name)
	n := Val{term = name_term(p, "Int", fmt.aprintf("(from_f%d %s)", v.type.bits, x), "cut"), type = type}
	zero := zero_of(v.type) or_else ""
	fact(p, fmt.aprintf("(=> (fp.geq %s %s) (<= 0 %s))", x, zero, n.term))
	fact(p, fmt.aprintf("(=> (fp.leq %s %s) (<= %s 0))", x, zero, n.term))
	for bits_kept in ([]uint{0, 1, 2, 4, 7, 8, 15, 16, 31, 32}) {
		if bits_kept < exponent {
			limit := float_term(v.type, power_real(bits_kept))
			fact(p, fmt.aprintf("(= (fp.lt %s %s) (< %s %s))", x, limit, n.term, power_text(bits_kept)))
		}
	}
	return settled(p, n)
}

@(private = "file")
power_real :: proc(n: uint) -> f64 {
	value := 1.0
	for _ in 0 ..< n {
		value *= 2
	}
	return value
}

@(private = "file")
compound_val :: proc(p: ^Prover, n: ^ast.Comp_Lit, want: ^PType) -> Val {
	type := want
	if n.type != nil {
		type = compound_type(p, n)
	}
	if type == nil {
		return refuse_proof(p, n, "the prover does not know the type of `%s`", short_text(p, n))
	}
	#partial switch type.kind {
	case .Struct:
		return struct_val(p, n, type)
	case .Bit_Set:
		return set_val(p, n, type)
	case .Array, .Matrix:
		zero, ok := zero_of(type)
		if !ok {
			break
		}
		return {term = name_term(p, type.sort, elements(p, n, type, zero), "array"), type = type}
	case .Slice:
		if type.dynamic_array || len(n.elems) == 0 {
			break
		}
		zero, ok := zero_of(type.elem)
		if !ok {
			break
		}
		row_sort := fmt.aprintf("(Array Int %s)", type.elem.sort)
		row := elements(p, n, type, fmt.aprintf("((as const %s) %s)", row_sort, zero))
		object := new_object(p)
		set_heap(p, type.elem, fmt.aprintf("(store %s %s %s)", heap_of(p, type.elem), object, row))
		return {term = fmt.aprintf("(slice %s 0 %d)", object, len(n.elems)), type = type}
	}
	if len(n.elems) == 0 {
		if zero, ok := zero_of(type); ok {
			return {term = zero, type = type}
		}
	}
	return refuse_proof(p, n, "the prover does not understand `%s`", short_text(p, n))
}

@(private = "file")
compound_type :: proc(p: ^Prover, n: ^ast.Comp_Lit) -> ^PType {
	if array, ok := n.type.derived.(^ast.Array_Type); ok && array.len != nil {
		if counted, is_unary := array.len.derived.(^ast.Unary_Expr); is_unary && counted.op.kind == .Question {
			for elem in n.elems {
				if _, named := elem.derived.(^ast.Field_Value); named {
					return nil // the highest one counts
				}
			}
			return ptype_of(p.types, fmt.aprintf("[%d]%s", len(n.elems), type_name_from(p, array.elem)))
		}
	}
	return type_from(p, n.type)
}

@(private = "file")
elements :: proc(p: ^Prover, n: ^ast.Comp_Lit, type: ^PType, zero: string) -> string {
	term := zero
	for elem, i in n.elems {
		at, value := i128(i), elem
		if pair, named := elem.derived.(^ast.Field_Value); named {
			key := val_of(p, pair.field, type.index)
			if !key.whole || type.kind != .Array {
				refuse_proof(p, pair, "the prover does not understand `%s`", short_text(p, pair))
				break
			}
			at, value = key.value, pair.value
		}
		v := convert(p, val_of(p, value, type.elem), type.elem, value)
		term = name_term(p, fmt.aprintf("(Array Int %s)", type.elem.sort), fmt.aprintf("(store %s %d %s)", term, at, v.term), "array")
	}
	return term
}

@(private = "file")
struct_val :: proc(p: ^Prover, n: ^ast.Comp_Lit, type: ^PType) -> Val {
	parts := make([]string, len(type.fields))
	for elem, i in n.elems {
		at, value := i, elem
		if pair, named := elem.derived.(^ast.Field_Value); named {
			at, value = -1, pair.value
			key, is_ident := pair.field.derived.(^ast.Ident)
			for f, j in type.fields {
				if is_ident && f.name == key.name {
					at = j
				}
			}
		}
		if at < 0 || at >= len(parts) {
			return refuse_proof(p, elem, "the prover cannot find the field of `%s`", short_text(p, elem))
		}
		parts[at] = convert(p, val_of(p, value, type.fields[at].type), type.fields[at].type, value).term
	}
	b := strings.builder_make()
	fmt.sbprintf(&b, "(%s", make_name(type))
	for part, i in parts {
		term := part
		if term == "" {
			zero, ok := zero_of(type.fields[i].type)
			// Zero of a type that cannot be looked into is some value of it.
			term = ok ? zero : unknown_term(p, type.fields[i].type.sort, "zero")
		}
		fmt.sbprintf(&b, " %s", term)
	}
	strings.write_string(&b, ")")
	return {term = name_term(p, type.sort, strings.to_string(b), "struct"), type = type}
}
