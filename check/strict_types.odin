package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:strings"

// What a type means to strict mode.
Kind :: enum {
	Unknown, // refused
	Plain, // holds no reference: any copy of it is safe
	Ref, // ^T, []T, string, cstring: points at memory that something owns
	Owner, // holds references itself: [dynamic]T, map, or a struct, union or array with one inside
	Raw, // rawptr, [^]T, any: nothing says what it points at
}

Strict_Field :: struct {
	name:   string,
	type:   string,
	entity: i32,
	static: bool, // marked `// static`: only ever holds literals
}

Strict_Types :: struct {
	texts:   map[string][dynamic]string, // the name of a type to what it is made of, one for each package that has it
	structs: map[string][dynamic][]Strict_Field, // those declared in the checked files
	static:  map[i32]bool, // field entities marked `// static`
	kinds:   map[string]Kind,
}

// These hold raw pointers that only the runtime reads.
@(rodata)
PLAIN_NAMES := []string {
	"bool", "b8", "b16", "b32", "b64", "int", "uint", "uintptr", "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32",
	"u64", "u128", "f16", "f32", "f64", "rune", "byte", "complex32", "complex64", "complex128", "quaternion64",
	"quaternion128", "quaternion256", "typeid", "Allocator", "Allocator_Error", "Source_Code_Location",
	"i16le", "i32le", "i64le", "i128le", "u16le", "u32le", "u64le", "u128le", "f16le", "f32le", "f64le",
	"i16be", "i32be", "i64be", "i128be", "u16be", "u32be", "u64be", "u128be", "f16be", "f32be", "f64be",
}

kind_of :: proc(t: ^Strict_Types, type: string) -> Kind {
	if kind, known := t.kinds[type]; known {
		return kind
	}
	// Two packages can use the same names the other way round, so that X holds a Y and Y holds an X. Neither is known then.
	name := strings.clone(type)
	t.kinds[name] = .Unknown
	kind := find_kind(t, type)
	t.kinds[name] = kind
	return kind
}

@(private = "file")
find_kind :: proc(t: ^Strict_Types, type: string) -> Kind {
	has :: strings.has_prefix
	s := strings.trim_space(type)
	switch {
	case s == "":
		return .Unknown
	case s == "rawptr" || s == "any" || has(s, "[^]") || has(s, "#soa"):
		return .Raw
	case has(s, "^") || has(s, "[]") || s == "string" || s == "cstring" || s == "untyped string" || s == "string16" || s == "cstring16":
		return .Ref
	case has(s, "[dynamic]") || has(s, "map["):
		return .Owner
	case has(s, "matrix[") || has(s, "bit_set[") || has(s, "enum") || has(s, "bit_field") || has(s, "proc") || has(s, "untyped"):
		return .Plain
	case has(s, "distinct "):
		return kind_of(t, s[len("distinct "):])
	case has(s, "["):
		return inside(kind_of(t, element_type(s)))
	case has(s, "struct"), has(s, "union"):
		return kind_of_parts(t, s)
	case has(s, "$"):
		return .Owner // a type parameter may turn out to be anything
	}
	for name in PLAIN_NAMES {
		if s == name {
			return .Plain
		}
	}
	name := base_name(s)
	if name in t.structs {
		worst := Kind.Plain
		for fields in t.structs[name] {
			for f in fields {
				worst = worse(worst, inside(kind_of(t, f.type)))
			}
		}
		return worst
	}
	texts, found := t.texts[name]
	if !found {
		return .Unknown
	}
	worst := Kind.Plain
	for text in texts {
		worst = worse(worst, kind_of(t, text))
	}
	return worst
}

// What a value is when it has a part of kind `k`.
@(private = "file")
inside :: proc(k: Kind) -> Kind {
	return .Owner if k == .Ref || k == .Raw else k
}

@(private = "file")
worse :: proc(a, b: Kind) -> Kind {
	if a == .Unknown || b == .Unknown {
		return .Unknown
	}
	return a if b == .Plain else b
}

@(private = "file")
kind_of_parts :: proc(t: ^Strict_Types, s: string) -> Kind {
	if strings.contains(s, " fields...}") || strings.contains(s, " variants...}") {
		return .Unknown // the compiler shortened it
	}
	worst := Kind.Plain
	for part in parts_of(s) {
		type := part
		if strings.has_prefix(s, "struct") {
			colon := strings.index(part, ": ")
			if colon < 0 {
				return .Unknown
			}
			type = part[colon + 2:]
		}
		worst = worse(worst, inside(kind_of(t, type)))
	}
	return worst
}

// "struct {a: int, b: []u8}" gives {"a: int", "b: []u8"}, "union {int, string}" gives {"int", "string"}.
parts_of :: proc(s: string) -> []string {
	open := strings.index_byte(s, '{')
	close := strings.last_index_byte(s, '}')
	if open < 0 || close < open {
		return nil
	}
	return split_types(s[open + 1:close])
}

// Splits at the commas that are not inside brackets.
split_types :: proc(s: string) -> []string {
	parts: [dynamic]string
	depth, start := 0, 0
	for i in 0 ..= len(s) {
		if i < len(s) {
			switch s[i] {
			case '(', '[', '{':
				depth += 1
			case ')', ']', '}':
				depth -= 1
			}
		}
		if i == len(s) || (s[i] == ',' && depth == 0) {
			if part := strings.trim_space(s[start:i]); part != "" {
				append(&parts, part)
			}
			start = i + 1
		}
	}
	return parts[:]
}

// "Pair($T=int)" gives "Pair".
base_name :: proc(s: string) -> string {
	paren := strings.index_byte(s, '(')
	return s[:paren] if paren > 0 else s
}

// What a named type is made of, or the type itself. "" when two packages have a type of that name.
spelled_out :: proc(t: ^Strict_Types, type: string) -> string {
	texts, found := t.texts[base_name(type)]
	if !found {
		return type
	}
	return texts[0] if len(texts) == 1 else ""
}

// A type as written in the source, in the form the compiler prints: without package names.
written_type :: proc(c: ^Check, e: ^ast.Expr) -> string {
	if e == nil {
		return ""
	}
	#partial switch n in e.derived {
	case ^ast.Ident:
		index := entity_at(c, n.pos.offset)
		type := entity_type(c, index)
		if named := entity(c, index) or_else nil; named != nil && named.kind == .Type && !strings.has_prefix(type, "$") {
			for prefix in ([]string{"struct", "union", "enum", "bit_field"}) {
				if strings.has_prefix(type, prefix) {
					return named.name
				}
			}
			return type
		}
		return n.name
	case ^ast.Selector_Expr:
		return written_type(c, n.field)
	case ^ast.Paren_Expr:
		return written_type(c, n.expr)
	case ^ast.Pointer_Type:
		return fmt.aprintf("^%s", written_type(c, n.elem))
	case ^ast.Array_Type:
		length := "" if n.len == nil else text_of(c, n.len)
		return fmt.aprintf("%s[%s]%s", n.tag != nil ? "#soa" : "", length, written_type(c, n.elem))
	case ^ast.Dynamic_Array_Type:
		return fmt.aprintf("%s[dynamic]%s", n.tag != nil ? "#soa" : "", written_type(c, n.elem))
	case ^ast.Map_Type:
		return fmt.aprintf("map[%s]%s", written_type(c, n.key), written_type(c, n.value))
	case ^ast.Distinct_Type:
		return written_type(c, n.type)
	case ^ast.Helper_Type:
		return written_type(c, n.type)
	case ^ast.Poly_Type:
		return text_of(c, n)
	case ^ast.Ellipsis:
		return fmt.aprintf("[]%s", written_type(c, n.expr))
	}
	return text_of(c, e)
}

is_type_expr :: proc(c: ^Check, e: ^ast.Expr) -> bool {
	#partial switch n in e.derived {
	case ^ast.Ident:
		named := entity(c, entity_at(c, n.pos.offset)) or_else nil
		return named != nil && named.kind == .Type
	case ^ast.Selector_Expr:
		return is_type_expr(c, n.field)
	case ^ast.Paren_Expr:
		return is_type_expr(c, n.expr)
	case ^ast.Pointer_Type, ^ast.Multi_Pointer_Type, ^ast.Array_Type, ^ast.Dynamic_Array_Type, ^ast.Map_Type, ^ast.Distinct_Type,
	     ^ast.Bit_Set_Type, ^ast.Matrix_Type, ^ast.Struct_Type, ^ast.Union_Type, ^ast.Enum_Type, ^ast.Proc_Type, ^ast.Poly_Type,
	     ^ast.Typeid_Type:
		return true
	case ^ast.Call_Expr:
		return is_type_expr(c, n.expr) && (len(n.args) == 0 || is_type_expr(c, n.args[0])) // Maybe(int)
	}
	return false
}

// Reads the struct declarations of one checked file. Refuses the fields strict mode cannot follow.
collect_structs :: proc(t: ^Strict_Types, c: ^Check) {
	Collector :: struct {
		c:    ^Check,
		t:    ^Strict_Types,
	}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		k := (^Collector)(v.data)
		decl, is_decl := node.derived.(^ast.Value_Decl)
		if !is_decl || is_inactive(k.c, node) {
			return v
		}
		for value, i in decl.values {
			body := value
			if made, is_distinct := body.derived.(^ast.Distinct_Type); is_distinct {
				body = made.type
			}
			type, is_struct := body.derived.(^ast.Struct_Type)
			if !is_struct || i >= len(decl.names) {
				continue
			}
			fields: [dynamic]Strict_Field
			for field in type.fields.list {
				for name in field.names {
					index := entity_at(k.c, name.pos.offset)
					static := has_mark(k.c, field.pos.line, "static")
					append(&fields, Strict_Field{text_of(k.c, name), entity_type(k.c, index), index, static})
					if static {
						k.t.static[index] = true
					}
				}
			}
			name := text_of(k.c, decl.names[i])
			if name not_in k.t.structs {
				k.t.structs[name] = {}
			}
			append(&k.t.structs[name], fields[:])
		}
		return v
	}
	k := Collector{c, t}
	v := ast.Visitor{visit, &k}
	for decl in c.file.decls {
		ast.walk(&v, decl)
	}
}
