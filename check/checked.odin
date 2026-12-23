/*
Not a rule. `-checked:OUT` writes a copy of the package in which integer arithmetic and casts to integers go through
`checked/arith.odin`, which panics when a result does not fit. `checked.sh` builds and runs that copy.

The copy of /a/b.odin is OUT/a/b.odin with the same line numbers. Imports of other packages lead to their copies, and
the folders of those packages are printed, one a line, so that `checked.sh` can copy them too.

Left alone: constants, which the compiler checks itself, lines and procedures marked `// wraps: reason`, and hashing,
told by a factor or term so large that wrapping must be meant (see `is_hashing`) or by products joined with `~`.
*/
package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:os"
import "core:path/filepath"
import "core:slice"
import "core:strconv"
import "core:strings"

WRAPS_MARK :: "wraps:"
HELPERS :: "odin_lint_checked" // the package name, and its folder in OUT

Edit :: struct {
	at, end: int, // the bytes replaced. Equal for an insertion
	text:    string,
	closes:  bool, // a closing parenthesis, which belongs to what ends here and goes before anything that starts here
}

Checked :: struct {
	c:           ^Check,
	out:         string,
	collections: map[string]string,
	edits:       [dynamic]Edit,
	marked:      map[int]bool, // lines on which wrapping is meant
	quiet_until: int, // offset up to which wrapping is meant
	packages:    map[string]bool,
	done:        int,
	unknown:     int, // arithmetic left alone because this does not know its type
}

write_checked :: proc(c: ^Check, out: string, collections: map[string]string, packages: ^map[string]bool) -> (done, unknown: int) {
	k := Checked {
		c           = c,
		out         = out,
		collections = collections,
		packages    = packages^,
	}
	for group in c.file.comments {
		for token in group.list {
			at := strings.index(token.text, WRAPS_MARK)
			if at >= 0 && strings.trim_space(token.text[at + len(WRAPS_MARK):]) != "" {
				k.marked[token.pos.line] = true
				k.marked[token.pos.line + 1] = true
			}
		}
	}
	name_end := c.file.pkg_decl.end.offset
	append(&k.edits, Edit{name_end, name_end, fmt.aprintf("; import %s \"checked:%s\"", HELPERS, HELPERS), false})
	v := ast.Visitor{checked_visit, &k}
	for decl in c.file.decls {
		ast.walk(&v, decl)
	}
	packages^ = k.packages

	path := strings.concatenate({out, c.file.fullpath})
	if err := os.make_directory_all(filepath.dir(path)); err != nil && err != .Exist {
		fail("cannot make the folder of", path, err)
	}
	if err := os.write_entire_file(path, transmute([]byte)apply_edits(c.file.src, k.edits[:])); err != nil {
		fail("cannot write", path, err)
	}
	return k.done, k.unknown
}

// Edits at one offset keep the order they were made in: the outer expression comes first.
apply_edits :: proc(src: string, edits: []Edit) -> string {
	slice.stable_sort_by(edits, proc(a, b: Edit) -> bool {
		return a.at != b.at ? a.at < b.at : a.closes && !b.closes
	})
	b := strings.builder_make()
	from := 0
	for e in edits {
		if e.at < from {
			fail("edits overlap at", src[max(0, e.at - 60):min(len(src), e.end + 30)])
		}
		strings.write_string(&b, src[from:e.at])
		strings.write_string(&b, e.text)
		from = e.end
	}
	strings.write_string(&b, src[from:])
	return strings.to_string(b)
}

checked_visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
	if node == nil {
		return nil
	}
	k := (^Checked)(v.data)
	quiet := node.pos.offset < k.quiet_until || k.marked[node.pos.line]
	#partial switch n in node.derived {
	case ^ast.Import_Decl:
		checked_import(k, n)
	case ^ast.Foreign_Import_Decl:
		for path in n.fullpaths {
			checked_file_path(k, path)
		}
	case ^ast.Value_Decl:
		if n.docs != nil {
			for token in n.docs.list {
				quiet ||= strings.contains(token.text, WRAPS_MARK)
			}
		}
		if quiet {
			k.quiet_until = max(k.quiet_until, n.end.offset)
		}
	case ^ast.Return_Stmt, ^ast.Expr_Stmt:
		if quiet {
			k.quiet_until = max(k.quiet_until, node.end.offset)
		}
	case ^ast.Assign_Stmt:
		if quiet {
			k.quiet_until = max(k.quiet_until, n.end.offset)
		} else {
			checked_assign(k, n)
		}
	case ^ast.Binary_Expr:
		if n.op.kind == .Xor && (is_product(n.left) || is_product(n.right)) { // `x * P ~ y * Q` is hashing
			k.quiet_until = max(k.quiet_until, n.end.offset)
		}
		if helper := helper_of(n.op.kind); helper != "" && !quiet && checked_wanted(k, n.left, n.right) {
			append(&k.edits, Edit{n.left.pos.offset, n.left.pos.offset, fmt.aprintf("%s.%s(", HELPERS, helper), false})
			append(&k.edits, Edit{n.op.pos.offset, n.op.pos.offset + len(n.op.text), ",", false})
			append(&k.edits, Edit{n.right.end.offset, n.right.end.offset, ")", true})
		}
	case ^ast.Type_Cast:
		if n.tok.kind == .Cast && !quiet && is_integer_name(named_type(k.c, n.type)) && varies(k.c, n.expr) {
			k.done += 1
			append(&k.edits, Edit{n.tok.pos.offset, n.tok.pos.offset + len(n.tok.text), HELPERS + ".to", false})
			append(&k.edits, Edit{n.close.offset, n.close.offset + 1, ", ", false})
			append(&k.edits, Edit{n.expr.end.offset, n.expr.end.offset, ")", true})
		}
	case ^ast.Call_Expr:
		if directive, ok := n.expr.derived.(^ast.Basic_Directive); ok {
			if strings.has_prefix(directive.name, "load") || directive.name == "exists" {
				checked_file_path(k, len(n.args) > 0 ? n.args[0] : nil)
			}
		} else if !quiet && len(n.args) == 1 && is_integer_name(named_type(k.c, n.expr)) && varies(k.c, n.args[0]) {
			k.done += 1
			append(&k.edits, Edit{n.pos.offset, n.pos.offset, HELPERS + ".to(", false})
			append(&k.edits, Edit{n.open.offset, n.open.offset + 1, ", ", false})
		}
	}
	return v
}

helper_of :: proc(op: tokenizer.Token_Kind) -> string {
	#partial switch op {
	case .Add, .Add_Eq:
		return "add"
	case .Sub, .Sub_Eq:
		return "sub"
	case .Mul, .Mul_Eq:
		return "mul"
	}
	return ""
}

// `x += y` becomes `x = add(x, y)`.
checked_assign :: proc(k: ^Checked, n: ^ast.Assign_Stmt) {
	helper := helper_of(n.op.kind)
	if helper == "" || len(n.lhs) != 1 || len(n.rhs) != 1 || !checked_wanted(k, n.lhs[0], n.rhs[0]) {
		return
	}
	if has_call(n.lhs[0]) { // it would run twice
		k.done -= 1
		k.unknown += 1
		return
	}
	text := fmt.aprintf("= %s.%s(%s,", HELPERS, helper, text_of(k.c, n.lhs[0]))
	append(&k.edits, Edit{n.op.pos.offset, n.op.pos.offset + len(n.op.text), text, false})
	append(&k.edits, Edit{n.rhs[0].end.offset, n.rhs[0].end.offset, ")", true})
}

checked_wanted :: proc(k: ^Checked, x, y: ^ast.Expr) -> bool {
	if !varies(k.c, x) && !varies(k.c, y) {
		return false
	}
	x_type, y_type := number_type(k.c, x), number_type(k.c, y)
	type := joint_type(x_type, y_type)
	if type == "" && !is_other_number(x_type) && !is_other_number(y_type) {
		k.unknown += 1
	}
	if !is_integer_name(type) || is_hashing(k.c, x, type) || is_hashing(k.c, y, type) {
		return false
	}
	k.done += 1
	return true
}

is_product :: proc(e: ^ast.Expr) -> bool {
	inner := e
	for {
		paren := inner.derived.(^ast.Paren_Expr) or_break
		inner = paren.expr
	}
	binary, ok := inner.derived.(^ast.Binary_Expr)
	return ok && binary.op.kind == .Mul
}

// Whether an operand is a constant that takes up more than half the bits of an unsigned type, as in
// `x * 0x9E3779B97F4A7C15`, or is itself arithmetic with one.
is_hashing :: proc(c: ^Check, operand: ^ast.Expr, type: string) -> bool {
	limit: u128
	switch type {
	case "u32":
		limit = 1 << 16
	case "u64", "uint", "uintptr":
		limit = 1 << 32
	case "u128":
		limit = 1 << 64
	case:
		return false
	}
	text: string
	#partial switch e in operand.derived {
	case ^ast.Paren_Expr:
		return is_hashing(c, e.expr, type)
	case ^ast.Binary_Expr:
		#partial switch e.op.kind {
		case .Add, .Sub, .Mul, .Xor:
			return is_hashing(c, e.left, type) || is_hashing(c, e.right, type)
		}
		return false
	case ^ast.Call_Expr: // `u64(0x9E37...)`
		return len(e.args) == 1 && named_type(c, e.expr) == type && is_hashing(c, e.args[0], type)
	case ^ast.Basic_Lit:
		text = e.tok.text
	case ^ast.Ident:
		text = constant_value(c, e.pos.offset)
	case ^ast.Selector_Expr:
		text = constant_value(c, e.field.pos.offset)
	}
	value, ok := strconv.parse_u128(text)
	return ok && value >= limit
}

constant_value :: proc(c: ^Check, offset: int) -> string {
	e, ok := entity(c, entity_at(c, offset))
	return ok && e.kind == .Constant ? e.value : ""
}

checked_import :: proc(k: ^Checked, n: ^ast.Import_Decl) {
	path := strings.trim(n.relpath.text, "\"`")
	dir: string
	if colon := strings.index_byte(path, ':'); colon >= 0 {
		root, known := k.collections[path[:colon]]
		if !known {
			return // core, base, vendor and shared stay as they are
		}
		dir = strings.concatenate({root, "/", path[colon + 1:]})
	} else {
		dir = strings.concatenate({filepath.dir(k.c.file.fullpath), "/", path})
	}
	cleaned, _ := filepath.clean(dir)
	k.packages[cleaned] = true
	at := n.relpath.pos.offset
	append(&k.edits, Edit{at, at + len(n.relpath.text), fmt.aprintf("\"checked:%s\"", cleaned[1:]), false})
}

// A path relative to the source file, which the copy has to reach from elsewhere.
checked_file_path :: proc(k: ^Checked, expr: ^ast.Expr) {
	if expr == nil {
		return
	}
	lit, ok := expr.derived.(^ast.Basic_Lit)
	if !ok || lit.tok.kind != .String {
		return
	}
	path := strings.trim(lit.tok.text, "\"`")
	if path == "" || path[0] == '/' || strings.contains_rune(path, ':') {
		return
	}
	cleaned, _ := filepath.clean(strings.concatenate({filepath.dir(k.c.file.fullpath), "/", path}))
	at := lit.pos.offset
	append(&k.edits, Edit{at, at + len(lit.tok.text), fmt.aprintf("\"originals:%s\"", cleaned[1:]), false})
}

UNTYPED :: "untyped"

is_integer_name :: proc(type: string) -> bool {
	switch type {
	case "int", "uint", "uintptr", "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128", "byte":
		return true
	}
	return false
}

// Whether a type is known to hold no integer arithmetic of its own: floats, and arrays and matrices of anything.
is_other_number :: proc(type: string) -> bool {
	switch type {
	case "f16", "f32", "f64", "bool", "string":
		return true
	}
	for prefix in ([?]string{"[", "matrix[", "bit_set[", "quaternion", "complex", "#simd["}) {
		if strings.has_prefix(type, prefix) {
			return true
		}
	}
	return false
}

// The type an expression names, seen through aliases. "" when it is not a type.
named_type :: proc(c: ^Check, expr: ^ast.Expr) -> string {
	if expr == nil {
		return ""
	}
	offset := -1
	#partial switch e in expr.derived {
	case ^ast.Paren_Expr:
		return named_type(c, e.expr)
	case ^ast.Ident:
		offset = e.pos.offset
	case ^ast.Selector_Expr:
		offset = e.field.pos.offset
	}
	e, ok := entity(c, offset < 0 ? -1 : entity_at(c, offset))
	return ok && e.kind == .Type && e.type >= 0 ? c.sem.types[e.type] : ""
}

// The type of an operand: UNTYPED for a constant that takes the type of the other one, "" when not known.
number_type :: proc(c: ^Check, expr: ^ast.Expr) -> string {
	if expr == nil {
		return ""
	}
	#partial switch e in expr.derived {
	case ^ast.Basic_Lit:
		return UNTYPED
	case ^ast.Paren_Expr:
		return number_type(c, e.expr)
	case ^ast.Selector_Expr:
		// `v.x` of an array names no declaration.
		if base := strings.trim_prefix(type_of(c, e.expr), "^"); strings.has_prefix(base, "[") && len(e.field.name) == 1 {
			return element_type(base)
		}
	case ^ast.Unary_Expr:
		return e.op.kind == .And ? type_of(c, expr) : number_type(c, e.expr)
	case ^ast.Binary_Expr:
		#partial switch e.op.kind {
		case .Add, .Sub, .Mul, .Quo, .Mod, .Mod_Mod, .And, .Or, .Xor, .And_Not:
			return joint_type(number_type(c, e.left), number_type(c, e.right))
		case .Shl, .Shr:
			return number_type(c, e.left)
		}
		return "bool"
	case ^ast.Ternary_If_Expr:
		return joint_type(number_type(c, e.x), number_type(c, e.y))
	case ^ast.Or_Else_Expr:
		return number_type(c, e.x)
	case ^ast.Type_Cast:
		return named_type(c, e.type)
	case ^ast.Call_Expr:
		if type := named_type(c, e.expr); type != "" {
			return type
		}
		callee := callee_of(c, e) or_break
		if callee.type != "" && strings.has_prefix(callee.type, "proc") {
			break
		}
		switch callee.name {
		case "len", "cap":
			return has_fixed_length(c, e) ? UNTYPED : "int"
		case "size_of", "align_of", "offset_of":
			return UNTYPED
		case "min", "max", "clamp", "abs":
			type := UNTYPED
			for arg in e.args {
				type = joint_type(type, number_type(c, arg))
			}
			return type
		}
	}
	type := type_of(c, expr)
	return strings.has_prefix(type, UNTYPED) ? UNTYPED : type
}

joint_type :: proc(x, y: string) -> string {
	switch {
	case x == "" || y == "":
		return ""
	case x == UNTYPED:
		return y
	case y == UNTYPED || x == y:
		return x
	}
	return ""
}

// Whether a value is only known when the program runs.
varies :: proc(c: ^Check, expr: ^ast.Expr) -> bool {
	State :: struct {
		c:     ^Check,
		found: bool,
	}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		s := (^State)(v.data)
		#partial switch n in node.derived {
		case ^ast.Call_Expr:
			if callee, ok := callee_of(s.c, n); ok {
				switch callee.name {
				case "size_of", "align_of", "offset_of", "type_of", "typeid_of":
					return nil
				case "len", "cap":
					if has_fixed_length(s.c, n) {
						return nil
					}
				}
				s.found ||= strings.has_prefix(callee.type, "proc")
			}
		case ^ast.Ident:
			if e, ok := entity(s.c, entity_at(s.c, n.pos.offset)); ok {
				s.found ||= e.kind == .Variable || (e.kind == .Parameter)
			}
		}
		return s.found ? nil : v
	}
	state := State{c, false}
	v := ast.Visitor{visit, &state}
	ast.walk(&v, expr)
	return state.found
}

// Whether a call of `len` or `cap` is a constant: that of a fixed array, or of something this does not know.
has_fixed_length :: proc(c: ^Check, call: ^ast.Call_Expr) -> bool {
	type := len(call.args) == 1 ? strings.trim_left(type_of(c, call.args[0]), "^") : ""
	switch {
	case type == "string", type == "cstring", strings.has_prefix(type, "[]"), strings.has_prefix(type, "[dynamic]"):
		return false
	case strings.has_prefix(type, "map["), strings.has_prefix(type, "#soa[]"), strings.has_prefix(type, "[^]"):
		return false
	}
	return true
}

has_call :: proc(expr: ^ast.Expr) -> bool {
	found: bool
	v := ast.Visitor{proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node != nil {
				_, is_call := node.derived.(^ast.Call_Expr)
				(^bool)(v.data)^ ||= is_call
			}
			return node == nil ? nil : v
		}, &found}
	ast.walk(&v, expr)
	return found
}
