package odin_lint

import "core:fmt"
import tf "core:odin/tool-format"
import "core:strconv"
import "core:strings"

/*
The types the prover knows, and how each is written for the solver.

Integers are whole numbers without a limit there, so that overflow is something to prove and not something that
happens. A pointer is an object and a place in it; a slice is the same with a length. What they point to is kept in
one "heap" for each type, which is sound because the prover refuses every way to see memory as another type.
*/

PType_Kind :: enum {
	Unknown, // the prover can carry it around, but not look inside
	Int,
	Untyped_Int,
	Bool,
	Float,
	Enum,
	Struct,
	Array,
	Matrix, // written like an array, row by row
	Bit_Set,
	Slice,
	Pointer,
}

PField :: struct {
	name: string,
	type: ^PType,
}

PType :: struct {
	kind:    PType_Kind,
	name:    string, // as the compiler writes it
	sort:    string, // in the solver's language
	bits:    uint, // Int, Float, Enum; Bit_Set: of the number it is kept in
	signed:  bool, // Int, Enum
	elem:    ^PType, // Array, Matrix, Bit_Set, Slice, Pointer
	count:   int, // Array, Matrix; Bit_Set: from the lowest number it can hold to the highest
	low:     i128, // Bit_Set: the lowest number it can hold
	columns: int, // Matrix
	index:   ^PType, // Array: the enum that counts its elements, or nil
	fields:  []PField, // Struct
	members: map[string]i128, // Enum
	closed:  bool, // Enum: all members are known
	inexact: bool, // Unknown: a complex number or a quaternion, of which only the arithmetic is known to be harmless
	string_like: bool, // Slice: a string, which has no writable elements
	dynamic_array: bool, // Slice: one that can grow, and starts at the first element of its object
}

PTypes :: struct {
	sem:      ^tf.Semantics,
	known:    map[string]^PType,
	written:  map[string]bool, // the texts of all types
	names:    map[string]string, // the name of a type to what it is made of, "" where two packages disagree
	declared: strings.Builder, // the solver's declarations for the structs seen so far
}

// The compiler writes a struct with many fields as "struct {17 fields...}".
SHORTENED :: " fields...}"

ptypes_init :: proc(t: ^PTypes, sem: ^tf.Semantics, spelled: map[i32]string) {
	t.sem = sem
	for text in sem.types {
		t.written[text] = true
	}
	for &e, i in sem.entities {
		if e.kind != .Type || e.type < 0 || e.name == "" {
			continue
		}
		text := sem.types[e.type]
		if strings.has_suffix(text, SHORTENED) {
			text = spelled[i32(i)] // "" if its source is not here
		}
		if old, seen := t.names[e.name]; seen && old != text {
			text = ""
		}
		t.names[e.name] = text
	}
	strings.write_string(&t.declared, PROVE_PRELUDE)
	for bits in ([]uint{8, 16, 32, 64, 128}) {
		declare_powers(&t.declared, bits)
	}
	add :: proc(t: ^PTypes, type: PType) {
		t.known[type.name] = new_clone(type)
	}
	for name, i in ([]string{"i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128"}) {
		add(t, {kind = .Int, name = name, sort = "Int", bits = 8 << uint(i % 5), signed = i < 5})
	}
	add(t, {kind = .Int, name = "int", sort = "Int", bits = 64, signed = true})
	add(t, {kind = .Int, name = "uint", sort = "Int", bits = 64})
	add(t, {kind = .Int, name = "byte", sort = "Int", bits = 8})
	add(t, {kind = .Int, name = "rune", sort = "Int", bits = 32, signed = true})
	for name, i in ([]string{"i16", "i32", "i64", "i128", "u16", "u32", "u64", "u128"}) {
		for order in ([]string{"le", "be"}) {
			add(t, {kind = .Int, name = strings.concatenate({name, order}), sort = "Int", bits = 16 << uint(i % 4), signed = i < 4})
		}
	}
	add(t, {kind = .Bool, name = "bool", sort = "Bool"})
	add(t, {kind = .Bool, name = "untyped bool", sort = "Bool"})
	add(t, {kind = .Untyped_Int, name = "untyped integer", sort = "Int"})
	add(t, {kind = .Untyped_Int, name = "untyped rune", sort = "Int"})
	add(t, {kind = .Float, name = "f16", sort = "(_ FloatingPoint 5 11)", bits = 16})
	add(t, {kind = .Float, name = "f32", sort = "(_ FloatingPoint 8 24)", bits = 32})
	add(t, {kind = .Float, name = "f64", sort = "(_ FloatingPoint 11 53)", bits = 64})
	add(t, {kind = .Float, name = "untyped float", sort = "(_ FloatingPoint 11 53)", bits = 64})
	add(t, {kind = .Slice, name = "string", sort = "Slice", elem = t.known["u8"], string_like = true})
	add(t, {kind = .Slice, name = "untyped string", sort = "Slice", elem = t.known["u8"], string_like = true})
	errors: map[string]i128
	for name, i in ([]string{"None", "Out_Of_Memory", "Invalid_Pointer", "Invalid_Argument", "Mode_Not_Implemented"}) {
		errors[name] = i128(i)
	}
	// Its members are not listed when the program does not name them. It may also have a type of that name itself.
	if made_of, named := t.names["Allocator_Error"]; !named || strings.contains(made_of, "Mode_Not_Implemented") {
		add(t, {kind = .Enum, name = "Allocator_Error", sort = "Int", bits = 8, members = errors, closed = true})
	}
}

PROVE_PRELUDE :: `(set-option :produce-models true)
(declare-sort Opaque 0)
(declare-datatypes ((Slice 0)) (((slice (s_obj Int) (s_off Int) (s_len Int)))))
(declare-datatypes ((Ptr 0)) (((ptr (p_obj Int) (p_idx Int)))))
(define-fun tdiv ((a Int) (b Int)) Int (ite (>= a 0) (div a b) (- (div (- a) b))))
(define-fun trem ((a Int) (b Int)) Int (- a (* b (tdiv a b))))
(define-fun fmod ((a Int) (b Int)) Int (ite (>= b 0) (mod a b) (- (mod (- a) (- b)))))
(declare-fun band (Int Int) Int)
(declare-fun bit (Int Int) Bool)
(assert (forall ((n Int)) (! (not (bit 0 n)) :pattern ((bit 0 n)))))
(declare-fun to_f16 (Int) (_ FloatingPoint 5 11))
(declare-fun to_f32 (Int) (_ FloatingPoint 8 24))
(declare-fun to_f64 (Int) (_ FloatingPoint 11 53))
(declare-fun from_f16 ((_ FloatingPoint 5 11)) Int)
(declare-fun from_f32 ((_ FloatingPoint 8 24)) Int)
(declare-fun from_f64 ((_ FloatingPoint 11 53)) Int)
`

// A name that the solver takes, whatever is in it.
smt_name :: proc(prefix, name: string) -> string {
	clean, _ := strings.replace_all(name, "|", "!")
	clean, _ = strings.replace_all(clean, "\\", "!")
	return fmt.aprintf("|%s%s|", prefix, clean)
}

ptype_of :: proc(t: ^PTypes, text: string) -> ^PType {
	s := strings.trim_space(text)
	if known, ok := t.known[s]; ok {
		return known
	}
	type := new(PType)
	type^ = {kind = .Unknown, name = strings.clone(s), sort = "Opaque"}
	t.known[type.name] = type // so a type that holds itself through a pointer ends
	has :: strings.has_prefix
	switch {
	case has(s, "^"):
		type.kind, type.sort, type.elem = .Pointer, "Ptr", ptype_of(t, s[1:])
	case has(s, "[]"):
		type.kind, type.sort, type.elem = .Slice, "Slice", ptype_of(t, s[2:])
	case has(s, "[dynamic]"):
		type.kind, type.sort, type.elem = .Slice, "Slice", ptype_of(t, s[len("[dynamic]"):])
		type.dynamic_array = true
	case has(s, "bit_set[") && strings.has_suffix(s, "]"):
		bit_set_type(t, type, s)
	case has(s, "matrix["):
		matrix_type(t, type, s)
	case has(s, "quaternion") || has(s, "complex"):
		type.inexact = true
	case has(s, "[") && !has(s, "[^]") && !has(s, "[["):
		array_type(t, type, s)
	case has(s, "struct {"):
		struct_type(t, type, s)
	case has(s, "enum "):
		enum_type(t, type, s)
	case:
		if made_of, named := t.names[s]; named && made_of != "" && made_of != s {
			named_type(t, type, made_of)
		}
	}
	if type.kind == .Unknown {
		// Nothing is known of its zero but that it is always the same.
		fmt.sbprintf(&t.declared, "(declare-const %s Opaque)\n", smt_name("zero:", type.name))
	}
	return type
}

@(private = "file")
named_type :: proc(t: ^PTypes, type: ^PType, made_of: string) {
	name := type.name
	switch {
	case strings.has_prefix(made_of, "struct {"):
		struct_type(t, type, made_of)
	case strings.has_prefix(made_of, "enum "):
		enum_type(t, type, made_of)
	case:
		under := ptype_of(t, made_of)
		type^ = under^
		type.name = name
	}
}

@(private = "file")
array_type :: proc(t: ^PTypes, type: ^PType, s: string) {
	close := strings.index_byte(s, ']')
	count, ok := strconv.parse_int(s[1:close])
	if !ok {
		index := ptype_of(t, s[1:close])
		if count = members_in_a_row(index); count == 0 {
			return
		}
		type.index = index
	}
	elem := ptype_of(t, s[close + 1:])
	type.kind, type.elem, type.count = .Array, elem, count
	type.sort = fmt.aprintf("(Array Int %s)", elem.sort)
}

// How many members an enum has, if they are 0, 1, 2 and so on without a gap. Otherwise 0.
members_in_a_row :: proc(type: ^PType) -> int {
	if type.kind != .Enum || !type.closed {
		return 0
	}
	seen: map[i128]bool
	for _, value in type.members {
		seen[value] = true
	}
	for i in 0 ..< len(seen) {
		if i128(i) not_in seen {
			return 0
		}
	}
	return len(seen)
}

@(private = "file")
struct_type :: proc(t: ^PTypes, type: ^PType, s: string) {
	open := strings.index_byte(s, '{')
	if open != len("struct ") || !strings.has_suffix(s, "}") {
		return // #packed, #raw_union and the like
	}
	fields: [dynamic]PField
	for part in split_top(s[open + 1:len(s) - 1]) {
		colon := strings.index(part, ": ")
		if colon < 0 {
			return
		}
		name := strings.trim_space(part[:colon])
		append(&fields, PField{strings.clone(name), ptype_of(t, part[colon + 2:])})
	}
	if len(fields) == 0 {
		return
	}
	type.kind, type.fields, type.sort = .Struct, fields[:], smt_name("", type.name)
	fmt.sbprintf(&t.declared, "(declare-datatypes ((%s 0)) (((%s", type.sort, make_name(type))
	for f in fields {
		fmt.sbprintf(&t.declared, " (%s %s)", field_name(type, f.name), f.type.sort)
	}
	strings.write_string(&t.declared, "))))\n")
}

@(private = "file")
enum_type :: proc(t: ^PTypes, type: ^PType, s: string) {
	open := strings.index_byte(s, '{')
	base := ptype_of(t, strings.trim_space(s[len("enum "):open]))
	if base.kind != .Int {
		return
	}
	type.kind, type.sort, type.bits, type.signed = .Enum, "Int", base.bits, base.signed
	for e in t.sem.entities {
		if e.kind == .Constant && e.type >= 0 && t.sem.types[e.type] == type.name {
			if value, ok := strconv.parse_i128(e.value); ok {
				type.members[e.name] = value
			}
		}
	}
	type.closed = true
	for part in split_top(s[open + 1:len(s) - 1]) {
		if part not_in type.members {
			type.closed = false
		}
	}
}

make_name :: proc(type: ^PType) -> string {
	return smt_name("make ", type.name)
}

field_name :: proc(type: ^PType, field: string) -> string {
	return fmt.aprintf("|%s.%s|", type.sort[1:len(type.sort) - 1], field)
}

// Splits at the commas that are in no bracket.
split_top :: proc(s: string) -> []string {
	parts: [dynamic]string
	depth, start := 0, 0
	for i in 0 ..< len(s) {
		switch s[i] {
		case '(', '[', '{':
			depth += 1
		case ')', ']', '}':
			depth -= 1
		case ',':
			if depth == 0 {
				append(&parts, strings.trim_space(s[start:i]))
				start = i + 1
			}
		}
	}
	if last := strings.trim_space(s[start:]); last != "" {
		append(&parts, last)
	}
	return parts[:]
}

int_limits :: proc(type: ^PType) -> (lo, hi: string) {
	if type.signed {
		return power_text(type.bits - 1, "(- %s)"), power_minus_one(type.bits - 1)
	}
	return "0", power_minus_one(type.bits)
}

// 2^n in decimal; n goes to 128, one more than an i128 holds.
power_text :: proc(n: uint, form := "%s") -> string {
	assert(n <= 128)
	if n == 128 {
		return fmt.aprintf(form, "340282366920938463463374607431768211456")
	}
	return fmt.aprintf(form, fmt.aprint(u128(1) << n))
}

// 2 to the power of n, for shifts of a number of so many bits. From there on a shift leaves nothing, or only the sign.
@(private = "file")
declare_powers :: proc(b: ^strings.Builder, bits: uint) {
	fmt.sbprintf(b, "(define-fun pow2_%d ((n Int)) Int ", bits)
	for n in 0 ..< bits {
		fmt.sbprintf(b, "(ite (= n %d) %s ", n, power_text(n))
	}
	strings.write_string(b, power_text(bits))
	for _ in 0 ..< bits {
		strings.write_byte(b, ')')
	}
	strings.write_string(b, ")\n")
}

power_minus_one :: proc(n: uint) -> string {
	assert(n <= 128)
	return fmt.aprint(n == 128 ? max(u128) : (u128(1) << n) - 1)
}

// What holds of every value of the type, as far as its outermost layer goes. Parts are dealt with when they are read.
in_type :: proc(type: ^PType, term, next: string) -> string {
	#partial switch type.kind {
	case .Int:
		lo, hi := int_limits(type)
		return fmt.aprintf("(<= %s %s %s)", lo, term, hi)
	case .Enum:
		if !type.closed || len(type.members) == 0 {
			lo, hi := int_limits(type)
			return fmt.aprintf("(<= %s %s %s)", lo, term, hi)
		}
		b := strings.builder_make()
		// Memory that was only cleared holds a zero, member or not.
		fmt.sbprintf(&b, "(or (= %s 0)", term)
		values: map[i128]bool
		for _, value in type.members {
			values[value] = true
		}
		for value in sorted_keys(values) { // in the same order in every run, see prove_answers.odin
			if value != 0 {
				fmt.sbprintf(&b, " (= %s %s)", term, int_text(value))
			}
		}
		strings.write_string(&b, ")")
		return strings.to_string(b)
	case .Slice:
		return fmt.aprintf(
			"(and (<= 0 (s_obj %s)) (< (s_obj %s) %s) (%s 0 (s_off %s)) (<= 0 (s_len %s) %s) (=> (= (s_obj %s) 0) (= (s_len %s) 0)))",
			term, term, next, type.dynamic_array ? "=" : "<=", term, term, MOST_ELEMENTS, term, term,
		)
	case .Pointer:
		return fmt.aprintf("(and (<= 0 (p_obj %s)) (< (p_obj %s) %s))", term, term, next)
	}
	return ""
}

// No object is larger than half the address space.
MOST_ELEMENTS :: "4611686018427387904"

int_text :: proc(value: i128) -> string {
	if value < 0 {
		return fmt.aprintf("(- %d)", u128(-(value + 1)) + 1)
	}
	return fmt.aprint(value)
}

zero_of :: proc(type: ^PType) -> (term: string, ok: bool) {
	switch type.kind {
	case .Int, .Untyped_Int, .Enum:
		return "0", true
	case .Bool:
		return "false", true
	case .Float:
		return fmt.aprintf("(_ +zero %s", type.sort[len("(_ FloatingPoint "):]), true
	case .Slice:
		return "(slice 0 0 0)", true
	case .Pointer:
		return "(ptr 0 0)", true
	case .Bit_Set:
		return "((as const (Array Int Bool)) false)", true
	case .Array, .Matrix:
		elem := zero_of(type.elem) or_return
		return fmt.aprintf("((as const %s) %s)", type.sort, elem), true
	case .Struct:
		b := strings.builder_make()
		fmt.sbprintf(&b, "(%s", make_name(type))
		for f in type.fields {
			fmt.sbprintf(&b, " %s", zero_of(f.type) or_return)
		}
		strings.write_string(&b, ")")
		return strings.to_string(b), true
	case .Unknown:
		return smt_name("zero:", type.name), true
	}
	return "", false
}

// `==` as Odin means it. The solver's own would compare arrays past their end.
equal_terms :: proc(type: ^PType, a, b: string) -> string {
	#partial switch type.kind {
	case .Float:
		return fmt.aprintf("(fp.eq %s %s)", a, b)
	case .Bit_Set:
		return each_member(type, "and true", " (= %s %s)", a, b)
	case .Array:
		if type.count > 8 {
			inner := equal_terms(type.elem, fmt.aprintf("(select %s eq!i)", a), fmt.aprintf("(select %s eq!i)", b))
			return fmt.aprintf("(forall ((eq!i Int)) (=> (and (<= 0 eq!i) (< eq!i %d)) %s))", type.count, inner)
		}
		out := strings.builder_make()
		strings.write_string(&out, "(and true")
		for i in 0 ..< type.count {
			inner := equal_terms(type.elem, fmt.aprintf("(select %s %d)", a, i), fmt.aprintf("(select %s %d)", b, i))
			fmt.sbprintf(&out, " %s", inner)
		}
		strings.write_string(&out, ")")
		return strings.to_string(out)
	case .Struct:
		out := strings.builder_make()
		strings.write_string(&out, "(and true")
		for f in type.fields {
			name := field_name(type, f.name)
			fmt.sbprintf(&out, " %s", equal_terms(f.type, fmt.aprintf("(%s %s)", name, a), fmt.aprintf("(%s %s)", name, b)))
		}
		strings.write_string(&out, ")")
		return strings.to_string(out)
	}
	return fmt.aprintf("(= %s %s)", a, b)
}
