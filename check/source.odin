package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:odin/parser"
import tf "core:odin/tool-format"
import "core:odin/tokenizer"
import "core:os"
import "core:strings"

Finding :: struct {
	rule:    string,
	file:    string,
	offset:  int,
	line:    int,
	column:  int,
	message: string,
}

// One procedure with a body. Procedures written inside others are listed on their own.
Proc :: struct {
	name: string, // "" for a literal with no name
	lit:  ^ast.Proc_Lit,
}

// What a rule gets: one parsed file and what the compiler knows about its names.
Check :: struct {
	sem:      ^tf.Semantics,
	exported: ^tf.Exported_File,
	file:     ^ast.File,
	procs:    []Proc,
	ignores:  map[int][dynamic]string, // line to the rules silenced there
	rule:     string,
	findings: [dynamic]Finding,
}

load_file :: proc(sem: ^tf.Semantics, exported: ^tf.Exported_File) -> (c: Check, ok: bool) {
	path := sem.files[exported.file]
	src, err := os.read_entire_file(path, context.allocator)
	if err != nil {
		return
	}
	file := new(ast.File)
	file.fullpath = path
	file.src = string(src)
	p := parser.default_parser()
	if !parser.parse_file(&p, file) || file.syntax_error_count > 0 {
		return
	}
	c = Check {
		sem      = sem,
		exported = exported,
		file     = file,
	}
	c.procs = collect_procs(file)
	collect_ignores(&c)
	return c, true
}

collect_procs :: proc(file: ^ast.File) -> []Proc {
	Collector :: struct {
		procs: [dynamic]Proc,
		names: map[^ast.Proc_Lit]string,
	}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		collector := (^Collector)(v.data)
		#partial switch n in node.derived {
		case ^ast.Value_Decl:
			for value, i in n.values {
				lit, is_lit := value.derived.(^ast.Proc_Lit)
				if !is_lit || i >= len(n.names) {
					continue
				}
				if name, is_ident := n.names[i].derived.(^ast.Ident); is_ident {
					collector.names[lit] = name.name
				}
			}
		case ^ast.Proc_Lit:
			if n.body != nil {
				append(&collector.procs, Proc{collector.names[n], n})
			}
		}
		return v
	}
	collector: Collector
	v := ast.Visitor{visit, &collector}
	for decl in file.decls {
		ast.walk(&v, decl)
	}
	return collector.procs[:]
}

IGNORE_MARK :: "lint:ignore "

collect_ignores :: proc(c: ^Check) {
	for group in c.file.comments {
		for token in group.list {
			at := strings.index(token.text, IGNORE_MARK)
			if at < 0 {
				continue
			}
			rest := token.text[at + len(IGNORE_MARK):]
			colon := strings.index_byte(rest, ':')
			if colon < 0 || strings.trim_space(rest[colon + 1:]) == "" {
				continue // no reason given, so nothing is silenced
			}
			rule := strings.trim_space(rest[:colon])
			for line in token.pos.line ..= token.pos.line + 1 {
				if line not_in c.ignores {
					c.ignores[line] = {}
				}
				append(&c.ignores[line], rule)
			}
		}
	}
}

// Reports once for each rule and position, unless the line is marked with an ignore comment.
report :: proc(c: ^Check, pos: tokenizer.Pos, format: string, args: ..any) {
	for rule in c.ignores[pos.line] {
		if rule == c.rule {
			return
		}
	}
	for f in c.findings {
		if f.offset == pos.offset && f.rule == c.rule {
			return
		}
	}
	append(
		&c.findings,
		Finding{c.rule, c.file.fullpath, pos.offset, pos.line, pos.column, fmt.aprintf(format, ..args)},
	)
}

line_of :: proc(c: ^Check, offset: int) -> int {
	return 1 + strings.count(c.file.src[:offset], "\n")
}

text_of :: proc(c: ^Check, node: ^ast.Node) -> string {
	return c.file.src[node.pos.offset:node.end.offset]
}

// The index in `sem.entities` of the declaration that the identifier at `offset` refers to, or makes. -1 if none.
entity_at :: proc(c: ^Check, offset: int) -> i32 {
	if found := tf.find_idents(c.exported.uses, offset); len(found) > 0 {
		return found[0].entity
	}
	if found := tf.find_idents(c.exported.definitions, offset); len(found) > 0 {
		return found[0].entity
	}
	return -1
}

entity :: proc(c: ^Check, index: i32) -> (e: ^tf.Entity, ok: bool) #optional_ok {
	if index < 0 {
		return nil, false
	}
	return &c.sem.entities[index], true
}

entity_type :: proc(c: ^Check, index: i32) -> string {
	e := entity(c, index) or_else nil
	if e == nil || e.type < 0 {
		return ""
	}
	return c.sem.types[e.type]
}

// True for code in a `when` branch the compiler did not take. It has no semantics.
is_inactive :: proc(c: ^Check, node: ^ast.Node) -> bool {
	ranges := c.exported.inactive
	for i := 0; i + 1 < len(ranges); i += 2 {
		if int(ranges[i]) <= node.pos.offset && node.pos.offset < int(ranges[i + 1]) {
			return true
		}
	}
	return false
}

// The type of an expression as the compiler writes it, or "" where this does not know.
type_of :: proc(c: ^Check, expr: ^ast.Expr) -> string {
	if expr == nil {
		return ""
	}
	#partial switch e in expr.derived {
	case ^ast.Ident:
		return entity_type(c, entity_at(c, e.pos.offset))
	case ^ast.Paren_Expr:
		return type_of(c, e.expr)
	case ^ast.Selector_Expr:
		return entity_type(c, entity_at(c, e.field.pos.offset))
	case ^ast.Deref_Expr:
		return strings.trim_prefix(type_of(c, e.expr), "^")
	case ^ast.Unary_Expr:
		inner := type_of(c, e.expr)
		if e.op.kind == .And {
			return inner == "" ? "" : fmt.aprintf("^%s", inner)
		}
		return inner
	case ^ast.Index_Expr:
		return element_type(type_of(c, e.expr))
	case ^ast.Type_Cast:
		return text_of(c, e.type)
	case ^ast.Call_Expr:
		results := result_types(c, e)
		return len(results) == 1 ? results[0] : ""
	case ^ast.Selector_Call_Expr:
		return type_of(c, e.call)
	}
	return ""
}

// "[dynamic]T", "[]T", "[4]T", "map[K]T" and pointers to them give "T". Anything else gives "".
element_type :: proc(type: string) -> string {
	t := strings.trim_prefix(type, "^")
	t = strings.trim_prefix(t, "map")
	if !strings.has_prefix(t, "[") {
		return ""
	}
	depth := 0
	for i in 0 ..< len(t) {
		switch t[i] {
		case '[':
			depth += 1
		case ']':
			depth -= 1
			if depth == 0 {
				return t[i + 1:]
			}
		}
	}
	return ""
}

is_pointer :: proc(type: string) -> bool {
	return strings.has_prefix(type, "^") || strings.has_prefix(type, "[^]") || type == "rawptr"
}

Callee :: struct {
	entity: i32,
	name:   string, // of the procedure itself. A group is resolved: `delete` gives "delete_map" and so on
	pkg:    string, // that declares it, "" for a local procedure
	called: string, // as written at the call, without its package
	type:   string, // "proc(...) -> ..."
}

// What a call calls. False for a cast written as a call, and for a call through anything but a name.
callee_of :: proc(c: ^Check, call: ^ast.Call_Expr) -> (callee: Callee, ok: bool) {
	ident: ^ast.Ident
	#partial switch e in ast.unparen_expr(call.expr).derived {
	case ^ast.Ident:
		ident = e
	case ^ast.Selector_Expr:
		ident = e.field
	case:
		return
	}
	index := entity_at(c, ident.pos.offset)
	e := entity(c, index) or_return
	type := entity_type(c, index)
	if e.kind == .Type || !(e.kind == .Builtin || strings.has_prefix(type, "proc")) {
		return
	}
	return {index, e.name, e.pkg, ident.name, type}, true
}

// The types a call returns, in order. Empty when it returns nothing or this does not know.
result_types :: proc(c: ^Check, call: ^ast.Call_Expr) -> []string {
	callee, ok := callee_of(c, call)
	if !ok {
		return nil
	}
	return results_of(callee.type)
}

// Splits "proc(...) -> (a: T, b: U)" into {"T", "U"}.
results_of :: proc(type: string) -> []string {
	open := strings.index_byte(type, '(')
	if open < 0 {
		return nil
	}
	close := matching_paren(type, open)
	arrow := strings.index(type[close:], "->")
	if close < 0 || arrow < 0 {
		return nil
	}
	rest := strings.trim_space(type[close + arrow + 2:])
	if strings.has_prefix(rest, "(") && matching_paren(rest, 0) == len(rest) - 1 {
		rest = rest[1:len(rest) - 1]
	}
	results: [dynamic]string
	depth, start := 0, 0
	for i in 0 ..= len(rest) {
		at_end := i == len(rest)
		if !at_end {
			switch rest[i] {
			case '(', '[', '{':
				depth += 1
			case ')', ']', '}':
				depth -= 1
			}
		}
		if at_end || (rest[i] == ',' && depth == 0) {
			part := strings.trim_space(rest[start:i])
			if name_end := strings.index(part, ": "); name_end >= 0 && !strings.contains_any(part[:name_end], "([{") {
				part = part[name_end + 2:]
			}
			append(&results, part)
			start = i + 1
		}
	}
	return results[:]
}

// The index of the parenthesis that closes the one at `open`. -1 when there is none.
matching_paren :: proc(s: string, open: int) -> int {
	depth := 0
	for i in open ..< len(s) {
		switch s[i] {
		case '(':
			depth += 1
		case ')':
			depth -= 1
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}
