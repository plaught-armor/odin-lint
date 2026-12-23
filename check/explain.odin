/*
What the compiler leaves out of its errors: the signature that was called, the fields that a type has, the package that
a name is really in, the import that is missing.

	odin-lint -explain [FILE] [-collection:NAME=DIR ...]

Reads what `odin` printed, from FILE or stdin, and prints one `help:` line for each thing it can add. It prints nothing
for an error that already says enough. Names are looked up in the source, so what it shows exists in the toolchain and
packages that are being compiled with. Collections other than Odin's own come from the nearest ols.json.
*/
package odin_lint

import "core:encoding/json"
import "core:fmt"
import "core:odin/ast"
import "core:odin/parser"
import "core:odin/tokenizer"
import "core:os"
import "core:path/filepath"
import "core:slice"
import "core:strconv"
import "core:strings"

MAX_HELPS :: 12
MAX_FIELDS :: 400 // bytes of a type's fields shown
MAX_NAMES :: 900 // bytes of field names shown for a type longer than that

Compile_Error :: struct {
	file:    string,
	line:    int,
	column:  int,
	message: string,
	more:    string, // the lines below the message, up to the next error
}

Help :: struct {
	file:  string,
	lines: [dynamic]int,
	text:  string,
}

Explain :: struct {
	index:       Index,
	root:        string, // of the toolchain
	collections: map[string]string,
	files:       map[string]^ast.File,
	everywhere:  []string, // folders of Odin's own packages, once asked for
	helps:       [dynamic]Help,
	follow_on:   [dynamic]Help, // errors that go away with another one
}

// Names that people bring from other languages or older versions of Odin, where likeness finds nothing.
Habit :: struct {
	wrong, package_path, right: string,
}

HABITS :: []Habit {
	{"math.is_finite", "core:math", "is_inf"},
	{"math.count_ones", "base:intrinsics", "count_ones"},
	{"os.Errno", "core:os", "Error"},
	{"os.Handle", "core:os", "File"},
	{"os.read_entire_file_from_handle", "core:os", "read_entire_file"},
	{"os.read_entire_file_from_filename", "core:os", "read_entire_file"},
	{"os.stream_from_handle", "core:os", "to_stream"},
	{"strconv.append_int", "core:strconv", "write_int"},
	{"strings.cut", "core:strings", "partition"},
	{"strings.cut_prefix", "core:strings", "trim_prefix"},
	{"strings.cut_suffix", "core:strings", "trim_suffix"},
	{"strings.remove_prefix", "core:strings", "trim_prefix"},
	{"strings.remove_suffix", "core:strings", "trim_suffix"},
	{"strings.to_int", "core:strconv", "parse_int"},
	{"testing.errorf", "core:testing", "expectf"},
	{"testing.log", "core:log", "info"},
	{"testing.logf", "core:log", "infof"},
}

explain :: proc(output: string, collections: map[string]string) -> (x: Explain) {
	x.root = strings.trim_right(ODIN_ROOT, "/")
	if set := os.get_env("ODIN_ROOT", context.allocator); set != "" {
		x.root = strings.trim_right(set, "/")
	}
	for name, dir in collections {
		x.collections[name] = dir
	}
	for name in ([]string{"base", "core", "vendor"}) {
		x.collections[name] = join_path(x.root, name)
	}
	for e in read_errors(output) {
		explain_one(&x, e)
	}
	return
}

print_helps :: proc(x: ^Explain) {
	for h, i in x.helps {
		if i == MAX_HELPS {
			fmt.printfln("help: %d more left out, fix these first", len(x.helps) - i)
			break
		}
		fmt.printfln("help: %s: %s", place(h), h.text)
	}
	for h in x.follow_on {
		fmt.printfln("help: %s: %s", place(h), h.text)
	}
}

place :: proc(h: Help) -> string {
	b := strings.builder_make()
	if h.file != "" {
		strings.write_string(&b, filepath.base(h.file))
		strings.write_byte(&b, ':')
	}
	for line, i in h.lines[:min(5, len(h.lines))] {
		fmt.sbprintf(&b, "%s%d", "," if i > 0 else "", line)
	}
	if len(h.lines) > 5 {
		strings.write_string(&b, ",...")
	}
	return strings.to_string(b)
}

// What the compiler prints with `-json-errors`.
Json_Errors :: struct {
	errors: []struct {
		pos:  struct {
			file:         string,
			line, column: int,
		},
		msgs: []string,
	},
}

// Finds the lines `FILE(LINE:COLUMN) Error: MESSAGE` and what belongs to each. Anything else is skipped.
// Output that is JSON as a whole is read as such.
read_errors :: proc(output: string) -> []Compile_Error {
	errors: [dynamic]Compile_Error
	if strings.has_prefix(strings.trim_space(output), "{") {
		report: Json_Errors
		if json.unmarshal(transmute([]byte)output, &report, allocator = context.allocator) == nil {
			for e in report.errors {
				if len(e.msgs) > 0 {
					message := strings.trim_prefix(strings.trim_prefix(e.msgs[0], "Syntax "), "Error: ")
					more := strings.join(e.msgs[1:], "\n")
					append(&errors, Compile_Error{e.pos.file, e.pos.line, e.pos.column, message, more})
				}
			}
			return errors[:]
		}
	}
	more: [dynamic]string
	text := output
	for line in strings.split_lines_iterator(&text) {
		e, ok := read_error(line)
		if ok || strings.contains(line, ".odin(") {
			if len(errors) > 0 {
				errors[len(errors) - 1].more = strings.join(more[:], "\n")
			}
			clear(&more)
		}
		if ok {
			append(&errors, e)
		} else {
			append(&more, line)
		}
	}
	if len(errors) > 0 {
		errors[len(errors) - 1].more = strings.join(more[:], "\n")
	}
	return errors[:]
}

read_error :: proc(line: string) -> (e: Compile_Error, ok: bool) {
	open := strings.index(line, ".odin(")
	if open < 0 {
		return
	}
	open += len(".odin")
	from := strings.last_index_any(line[:open], " \t'\"") + 1
	e.file = line[from:open]
	rest := line[open + 1:]
	close := strings.index_byte(rest, ')')
	if close < 0 {
		return
	}
	row, _, column := strings.partition(rest[:close], ":")
	e.line = strconv.parse_int(row, 10) or_return
	e.column = strconv.parse_int(column, 10) or_return
	rest = strings.trim_left_space(rest[close + 1:])
	rest = strings.trim_prefix(rest, "Syntax ")
	if !strings.has_prefix(rest, "Error: ") {
		return
	}
	e.message = strings.trim_space(rest[len("Error: "):])
	return e, true
}

add_help :: proc(x: ^Explain, e: Compile_Error, format: string, args: ..any) {
	put_help(&x.helps, e.file, e.line, fmt.aprintf(format, ..args))
}

put_help :: proc(helps: ^[dynamic]Help, file: string, line: int, text: string) {
	for &h in helps {
		if h.text == text && h.file == file {
			if !slice.contains(h.lines[:], line) {
				append(&h.lines, line)
			}
			return
		}
	}
	h := Help{file = file, text = text}
	append(&h.lines, line)
	append(helps, h)
}

explain_one :: proc(x: ^Explain, e: Compile_Error) {
	m := e.message
	has :: strings.contains
	switch {
	case has(m, "invalid type") || has(m, "not got a determined type yet"):
		put_help(&x.follow_on, e.file, e.line, "follows from another error, fix that one first")
	case strings.has_prefix(m, "Unknown library collection"):
		explain_collection(x, e)
	case strings.has_prefix(m, "Path does not exist: "):
		explain_no_package(x, e, strings.trim_space(m[len("Path does not exist: "):]))
	case has(m, "is not declared by '") || has(m, "is not exported by '"):
		explain_missing_name(x, e)
	case strings.has_prefix(m, "Undeclared name for type") || strings.has_prefix(m, "Undeclared name '"):
		if type := quoted(m, 1); type != "" {
			explain_fields(x, e, type, quoted(m, 0))
		}
	case strings.has_prefix(m, "Undeclared name: "):
		explain_undeclared(x, e, strings.trim_space(m[len("Undeclared name: "):]))
	case has(m, "has no field"):
		explain_no_field(x, e)
	case has(m, "in a procedure argument"),
	     has(m, "is missing in procedure call"),
	     strings.has_prefix(m, "Too many arguments for"),
	     strings.has_prefix(m, "Too few arguments for"),
	     strings.has_prefix(m, "Assignment count mismatch"),
	     strings.has_prefix(m, "Cannot convert "),
	     has(m, "-valued expression found where single value expected"),
	     strings.has_prefix(m, "Cannot determine polymorphic type"):
		explain_call(x, e)
	case has(m, "in structure literal, expected"):
		explain_literal(x, e)
	case strings.has_prefix(m, "String concatenation is only allowed"):
		add_help(x, e, "join strings with strings.concatenate({{a, b}}), or fmt.tprintf(\"%%s%%s\", a, b) for one that is only needed until the next free_all")
	case strings.has_prefix(m, "Cannot slice array") && has(m, "not addressable"):
		add_help(x, e, "parameters and results have no address: copy it to a variable first (`a := a`), or take a pointer")
	}
}

// The nth part of a message that stands in single quotes.
quoted :: proc(message: string, nth: int) -> string {
	parts := strings.split(message, "'")
	at := nth * 2 + 1
	return parts[at] if at < len(parts) - 1 else ""
}

/* Names */

explain_missing_name :: proc(x: ^Explain, e: Compile_Error) {
	name, pkg := quoted(e.message, 0), quoted(e.message, 1)
	dir, found := imported_dir(x, e.file, pkg)
	if !found {
		return
	}
	if d, exists := find_declaration(&x.index, dir, name); exists && d.private {
		add_help(x, e, "%s.%s is private to its package, declared at %s:%d", pkg, name, d.file, d.line)
		return
	}
	for habit in HABITS {
		if habit.wrong == fmt.tprintf("%s.%s", pkg, name) {
			target, _ := collection_dir(x, e.file, habit.package_path)
			if d, ok := find_declaration(&x.index, target, habit.right); ok {
				add_help(x, e, "there is no %s; use, from \"%s\": %s", habit.wrong, habit.package_path, shown(x, d, target))
				return
			}
		}
	}
	lines: [dynamic]string
	for other in elsewhere(x, e.file, name) {
		append(&lines, other)
	}
	if len(lines) == 0 {
		for d in closest(declarations(&x.index, dir), name, 0.5, 4) {
			append(&lines, fmt.aprintf("%s.%s", pkg, shown(x, d, dir)))
		}
	}
	if len(lines) == 0 {
		add_help(x, e, "%s has nothing like %s; its source is in %s", pkg, name, dir)
	} else {
		add_help(x, e, "there is no %s.%s; there is\n\t%s", pkg, name, strings.join(lines[:], "\n\t"))
	}
}

explain_undeclared :: proc(x: ^Explain, e: Compile_Error, name: string) {
	if len(name) < 2 {
		return
	}
	best: string
	for dir in odin_packages(x) {
		if filepath.base(dir) == name && (best == "" || len(dir) < len(best)) {
			best = dir
		}
	}
	file, parsed := user_file(x, e.file)
	if best != "" && !(parsed && imports(file, name)) {
		add_help(x, e, "add `import \"%s\"`", import_path(x, best))
		return
	}

	own := filepath.dir(e.file)
	if d, ok := find_declaration(&x.index, own, name); ok {
		if d.private {
			add_help(x, e, "%s is private to %s, line %d", name, filepath.base(d.file), d.line)
		}
		return
	}
	lines: [dynamic]string
	if parsed {
		for imp in file.imports {
			dir, found := import_dir(x, e.file, imp)
			if !found {
				continue
			}
			if d, ok := find_declaration(&x.index, dir, name); ok && !d.private {
				append(&lines, fmt.aprintf("%s.%s", import_name(imp), shown(x, d, dir)))
			}
		}
	}
	if len(lines) == 0 && !strings.contains(e.more, "Did you mean") {
		for d in closest(declarations(&x.index, own), name, 0.66, 3) {
			append(&lines, shown(x, d, own))
		}
	}
	if len(lines) == 0 {
		for other in elsewhere(x, e.file, name) {
			append(&lines, other)
		}
	}
	if len(lines) > 0 {
		add_help(x, e, "%s is not declared here; there is\n\t%s", name, strings.join(lines[:], "\n\t"))
	}
}

// Where Odin's own packages declare exactly `name`, three at most.
elsewhere :: proc(x: ^Explain, file, name: string) -> []string {
	out: [dynamic]string
	for dir in odin_packages(x) {
		if strings.has_prefix(dir, x.collections["vendor"]) || strings.contains(dir, "/sys/") {
			continue
		}
		if d, ok := find_declaration(&x.index, dir, name); ok && !d.private && len(out) < 3 {
			append(&out, fmt.aprintf("%s.%s   (import \"%s\")", filepath.base(dir), shown(x, d, dir), import_path(x, dir)))
		}
	}
	return out[:]
}

/* Types */

explain_no_field :: proc(x: ^Explain, e: Compile_Error) {
	m := e.message
	at := strings.index(m, "has no field")
	names := strings.split(m[:at], "'")
	if len(names) < 3 {
		return
	}
	field := quoted(m[at:], 0)
	explain_fields(x, e, names[len(names) - 2], field)
}

explain_fields :: proc(x: ^Explain, e: Compile_Error, written, field: string) {
	type := strings.trim_left(written, "^")
	is_list := strings.has_prefix(type, "[") || strings.has_prefix(type, "map[")
	if instead, known := list_habit(field); is_list && known {
		add_help(x, e, "%s is not a field; Odin has no methods, so use %s", field, instead)
		return
	}
	// A procedure of the file's own package, or a built-in one like append, called as if it were a method.
	if p, from, called := called_name(x, e.file, field); called && is_list {
		add_help(x, e, "%s is not a field; Odin has no methods, so call %s", field, shown(x, p, from))
		return
	}
	if strings.has_prefix(type, "[2]") || strings.has_prefix(type, "[3]") || strings.has_prefix(type, "[4]") {
		letters, _ := strings.substring_to("xyzw", int(type[1] - '0'))
		add_help(x, e, "%s has the fields %s, alone or together (v.x, v.xy); reach the rest of an item by index", written, letters)
		return
	}
	if is_list {
		add_help(x, e, "%s is a list of items: index it, or loop over it, to reach a field", written)
		return
	}
	type, _, _ = strings.partition(type, "(")
	d, dir, ok := find_type(x, e.file, type)
	if !ok {
		return
	}
	// The name of a procedure can also be a field's name written wrong: then say both.
	or_field := ""
	if d.kind == .Struct {
		if near := closest(fields_of(d.text), field, 0.7, 1); len(near) > 0 {
			or_field = fmt.aprintf(", unless the field %s is meant", near[0].text)
		}
	}
	// Odin has no methods, so a missing field is often a procedure that takes the value.
	for p in declarations(&x.index, dir) {
		if p.kind != .Procedure || p.private || !takes_first(p.params, d.name) {
			continue
		}
		if p.name == field || strings.has_suffix(p.name, fmt.tprintf("_%s", field)) {
			add_help(x, e, "%s is not a field; Odin has no methods, so call %s%s", field, shown(x, p, dir), or_field)
			return
		}
	}
	if p, from, called := called_name(x, e.file, field); called {
		add_help(x, e, "%s is not a field; Odin has no methods, so call %s%s", field, shown(x, p, from), or_field)
		return
	}
	if d.kind != .Struct && d.kind != .Enum {
		add_help(x, e, "%s", d.text)
		return
	}
	add_help(x, e, "%s %s: %s", d.name, "values" if d.kind == .Enum else "fields", fields_shown(d.text, field))
	// A `using` field lends the type its own fields as well.
	for part in split_fields(braced(d.text)) {
		if strings.has_prefix(part, "using ") {
			_, _, lender := strings.partition(part, ":")
			lender = strings.trim_left(lender, " ^")
			if l, _, found := find_type(x, d.file, lender); found && l.kind == .Struct {
				add_help(x, e, "and through using, %s fields: %s", lender, fields_shown(l.text, field))
			}
		}
	}
}

// What to write for a method that lists have in other languages.
list_habit :: proc(field: string) -> (instead: string, known: bool) {
	switch field {
	case "length", "size", "count", "len":
		return "len(x)", true
	case "push", "push_back", "add":
		return "append(&x, item)", true
	case "contains", "includes":
		return "`key in x` for a map, or slice.contains(x[:], item)", true
	case "is_empty", "empty":
		return "len(x) == 0", true
	case "keys", "values", "items":
		return "`for key, value in x`", true
	case "sort":
		return "slice.sort(x[:])", true
	}
	return
}

// The fields of a type as declarations, so that `closest` can rank them.
fields_of :: proc(text: string) -> []Decl {
	out: [dynamic]Decl
	for field in split_fields(braced(text)) {
		name, _, _ := strings.partition(field, ":")
		append(&out, Decl{name = strings.trim_space(name), text = field})
	}
	return out[:]
}

// The fields written between a type's braces, one by one.
split_fields :: proc(body: string) -> []string {
	out: [dynamic]string
	depth, start := 0, 0
	for i in 0 ..= len(body) {
		if i < len(body) {
			switch body[i] {
			case '(', '[', '{':
				depth += 1
			case ')', ']', '}':
				depth -= 1
			}
			if body[i] != ',' || depth > 0 {
				continue
			}
		}
		append(&out, strings.trim_space(body[start:i]))
		start = i + 1
	}
	return out[:]
}

// The fields of a type. When they are too long to show, the ones closest to `wanted` and then every name.
fields_shown :: proc(text, wanted: string) -> string {
	body := braced(text)
	if len(body) <= MAX_FIELDS {
		return body
	}
	fields := fields_of(text)
	names: [dynamic]string
	for f in fields {
		append(&names, f.name)
	}
	all := strings.join(names[:], ", ")
	if len(all) > MAX_NAMES {
		cut := strings.last_index_byte(all[:MAX_NAMES], ',')
		all = fmt.aprintf("%s, ...", all[:cut if cut > 0 else MAX_NAMES])
	}
	near := closest(fields, wanted, 0.3, 3)
	if len(near) == 0 {
		return all
	}
	b := strings.builder_make()
	for d in near {
		fmt.sbprintf(&b, "%s, ", d.text)
	}
	fmt.sbprintf(&b, "out of %s", all)
	return strings.to_string(b)
}

explain_literal :: proc(x: ^Explain, e: Compile_Error) {
	file, parsed := user_file(x, e.file)
	if !parsed {
		return
	}
	Finder :: struct {
		offset: int,
		found:  ^ast.Comp_Lit,
	}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		f := (^Finder)(v.data)
		if lit, is_lit := node.derived.(^ast.Comp_Lit); is_lit && lit.type != nil && lit.pos.offset <= f.offset && f.offset <= lit.end.offset {
			f.found = lit // the walk goes inwards, so the last one is the innermost
		}
		return v
	}
	finder := Finder{offset = offset_of(file, e.line, e.column)}
	walk_file(file, visit, &finder)
	if finder.found == nil || finder.found.type == nil {
		return
	}
	explain_fields(x, e, source_of(file, finder.found.type), "")
}

find_type :: proc(x: ^Explain, file, type: string) -> (d: Decl, dir: string, ok: bool) {
	pkg, dot, name := strings.partition(type, ".")
	if dot != "" {
		dir = imported_dir(x, file, pkg) or_return
		d, ok = find_declaration(&x.index, dir, name)
		return
	}
	dir = filepath.dir(file)
	if d, ok = find_declaration(&x.index, dir, type); ok {
		return
	}
	// The compiler does not say which package a type is from. One import that has it settles that; two do not.
	parsed := user_file(x, file) or_return
	hits := 0
	for imp in parsed.imports {
		from, found := import_dir(x, file, imp)
		if !found {
			continue
		}
		if other, has := find_declaration(&x.index, from, type); has {
			d, dir = other, from
			hits += 1
		}
	}
	return d, dir, hits == 1
}

// Whether the first of `params` is a `type` or a pointer to one.
takes_first :: proc(params, type: string) -> bool {
	_, colon, rest := strings.partition(params, ":")
	if colon == "" {
		return false
	}
	return leading_name(strings.trim_left(rest, " ^$")) == type
}

// What stands between the outer braces of a type.
braced :: proc(text: string) -> string {
	open := strings.index_byte(text, '{')
	return text if open < 0 else strings.trim(text[open + 1:], " {},")
}

// The same, cut when it is long.
inside :: proc(text: string) -> string {
	body := braced(text)
	if len(body) <= MAX_FIELDS {
		return body
	}
	cut := strings.last_index_byte(body[:MAX_FIELDS], ',')
	return fmt.aprintf("%s, ...", body[:cut if cut > 0 else MAX_FIELDS])
}

/* Calls */

explain_call :: proc(x: ^Explain, e: Compile_Error) {
	file, parsed := user_file(x, e.file)
	if !parsed {
		return
	}
	Finder :: struct {
		offset:   int,
		argument: bool,
		line:     bool,
		found:    ^ast.Call_Expr,
	}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		f := (^Finder)(v.data)
		#partial switch n in node.derived {
		case ^ast.Call_Expr:
			if f.line {
				break
			}
			if !f.argument {
				if n.pos.offset == f.offset {
					f.found = n
				}
				break
			}
			for arg in n.args {
				if arg.pos.offset <= f.offset && f.offset < arg.end.offset {
					f.found = n
				}
			}
		case ^ast.Assign_Stmt:
			if f.line && n.pos.offset == f.offset && len(n.rhs) == 1 {
				f.found = call_in(n.rhs[0])
			}
		case ^ast.Value_Decl:
			if f.line && n.pos.offset == f.offset && len(n.values) == 1 {
				f.found = call_in(n.values[0])
			}
		}
		return v
	}
	finder := Finder {
		offset   = offset_of(file, e.line, e.column),
		argument = strings.contains(e.message, "in a procedure argument") ||
		           strings.contains(e.message, "polymorphic") ||
		           strings.has_prefix(e.message, "Cannot convert "),
		line     = strings.has_prefix(e.message, "Assignment count"),
	}
	walk_file(file, visit, &finder)
	if finder.found == nil {
		return
	}
	d, dir, ok := callee_declaration(x, e.file, finder.found)
	if !ok {
		return
	}
	add_help(x, e, "%s", shown(x, d, dir))
}

call_in :: proc(expr: ^ast.Expr) -> ^ast.Call_Expr {
	#partial switch n in expr.derived {
	case ^ast.Call_Expr:
		return n
	case ^ast.Or_Return_Expr:
		return call_in(n.expr)
	case ^ast.Or_Else_Expr:
		return call_in(n.x)
	case ^ast.Paren_Expr:
		return call_in(n.expr)
	}
	return nil
}

callee_declaration :: proc(x: ^Explain, file: string, call: ^ast.Call_Expr) -> (d: Decl, dir: string, ok: bool) {
	#partial switch n in call.expr.derived {
	case ^ast.Ident:
		return called_name(x, file, n.name)
	case ^ast.Selector_Expr:
		pkg := n.expr.derived.(^ast.Ident) or_return
		if n.field == nil {
			return
		}
		dir = imported_dir(x, file, pkg.name) or_return
		d, ok = find_declaration(&x.index, dir, n.field.name)
	}
	return d, dir, ok && (d.kind == .Procedure || d.kind == .Group)
}

// The procedure a bare name calls in `file`: one of its own package, or a built-in one.
called_name :: proc(x: ^Explain, file, name: string) -> (d: Decl, dir: string, ok: bool) {
	dir = filepath.dir(file)
	if d, ok = find_declaration(&x.index, dir, name); !ok {
		dir = join_path(x.collections["base"], "runtime")
		d, ok = find_declaration(&x.index, dir, name)
	}
	return d, dir, ok && (d.kind == .Procedure || d.kind == .Group)
}

// A declaration as shown to the reader. A group shows its members, as it says nothing itself.
shown :: proc(x: ^Explain, d: Decl, dir: string) -> string {
	if d.kind == .Group {
		names := strings.split(inside(d.text), ",")
		for &name in names {
			name = strings.trim_space(name)
		}
		members: [dynamic]string
		for name in names {
			// Versions for one byte order repeat the plain one: `is_inf_f16le` that of `is_inf_f16`.
			order := strings.has_suffix(name, "le") || strings.has_suffix(name, "be")
			if !order || !slice.contains(names, name[:len(name) - 2]) {
				append(&members, name)
			}
		}
		b := strings.builder_make()
		fmt.sbprintf(&b, "%s, one of", d.name)
		for member, i in members {
			if i == 6 {
				fmt.sbprintf(&b, "\n\t\t... and %d more", len(members) - i)
				break
			}
			if m, ok := find_declaration(&x.index, dir, member); ok {
				fmt.sbprintf(&b, "\n\t\t%s", without_location(m.text))
			}
		}
		return strings.to_string(b)
	}
	if d.kind == .Struct || d.kind == .Enum {
		return fmt.aprintf("%s :: %s {{%s}}", d.name, "enum" if d.kind == .Enum else "struct", inside(d.text))
	}
	return without_location(d.text)
}

// Signatures without the caller's location, which nobody passes.
without_location :: proc(text: string) -> string {
	out, _ := strings.remove_all(text, ", loc := #caller_location")
	return out
}

/* Files and packages */

user_file :: proc(x: ^Explain, path: string) -> (file: ^ast.File, ok: bool) {
	if known, seen := x.files[path]; seen {
		return known, known != nil
	}
	x.files[path] = nil
	src, err := os.read_entire_file(path, context.allocator)
	if err != nil {
		return
	}
	file = new(ast.File)
	file.fullpath = path
	file.src = string(src)
	p := parser.default_parser()
	p.err = proc(pos: tokenizer.Pos, msg: string, args: ..any) {} // the compiler has said it already
	p.warn = p.err
	parser.parse_file(&p, file) // what it could read of a broken file will do
	x.files[path] = file
	return file, true
}

walk_file :: proc(file: ^ast.File, visit: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor, data: rawptr) {
	v := ast.Visitor{visit, data}
	for decl in file.decls {
		ast.walk(&v, decl)
	}
}

source_of :: proc(file: ^ast.File, node: ^ast.Node) -> string {
	return file.src[node.pos.offset:node.end.offset]
}

offset_of :: proc(file: ^ast.File, line, column: int) -> int {
	at := 0
	for _ in 1 ..< line {
		next := strings.index_byte(file.src[at:], '\n')
		if next < 0 {
			break
		}
		at += next + 1
	}
	return at + column - 1
}

import_name :: proc(imp: ^ast.Import_Decl) -> string {
	if imp.name.text != "" {
		return imp.name.text
	}
	path := strings.trim(imp.relpath.text, "\"`")
	_, _, after := strings.partition(path, ":")
	return filepath.base(after if after != "" else path)
}

imports :: proc(file: ^ast.File, name: string) -> bool {
	for imp in file.imports {
		if import_name(imp) == name {
			return true
		}
	}
	return false
}

// The folder of the package that `file` imports as `name`.
imported_dir :: proc(x: ^Explain, file, name: string) -> (dir: string, ok: bool) {
	parsed := user_file(x, file) or_return
	for imp in parsed.imports {
		if import_name(imp) == name {
			return import_dir(x, file, imp)
		}
	}
	// A package may call itself something else than its folder is called.
	for imp in parsed.imports {
		from := import_dir(x, file, imp) or_continue
		if imp.name.text == "" && package_name(x, from) == name {
			return from, true
		}
	}
	return
}

package_name :: proc(x: ^Explain, dir: string) -> string {
	for d in declarations(&x.index, dir) {
		data, err := os.read_entire_file(d.file, context.allocator)
		if err != nil {
			return ""
		}
		text := string(data)
		for line in strings.split_lines_iterator(&text) {
			if strings.has_prefix(line, "package ") {
				return leading_name(strings.trim_left_space(line[len("package "):]))
			}
		}
		return ""
	}
	return ""
}

import_dir :: proc(x: ^Explain, file: string, imp: ^ast.Import_Decl) -> (dir: string, ok: bool) {
	path := strings.trim(imp.relpath.text, "\"`")
	if strings.contains(path, ":") {
		return collection_dir(x, file, path)
	}
	return join_path(filepath.dir(file), path), true
}

collection_dir :: proc(x: ^Explain, file, path: string) -> (dir: string, ok: bool) {
	name, _, rest := strings.partition(path, ":")
	if base, known := x.collections[name]; known {
		return join_path(base, rest), true
	}
	for c in ols_collections(filepath.dir(file)) {
		if c.name == name {
			return join_path(c.path, rest), true
		}
	}
	base := guess_collection(file, name) or_return
	return join_path(base, rest), true
}

// The folder that collection `name` most likely stands for when nothing says so: the nearest one above `file` that is
// called `name`, or that itself holds the packages. Every import of the collection in `file` must lead to a folder there.
guess_collection :: proc(file, name: string) -> (base: string, ok: bool) {
	data, err := os.read_entire_file(file, context.allocator)
	if err != nil {
		return
	}
	paths: [dynamic]string
	start := fmt.tprintf("\"%s:", name)
	for line in strings.split_lines(string(data)) {
		if !strings.has_prefix(strings.trim_space(line), "import") {
			continue
		}
		if at := strings.index(line, start); at >= 0 {
			rest := line[at + len(start):]
			if end := strings.index_byte(rest, '"'); end > 0 {
				append(&paths, rest[:end])
			}
		}
	}
	if len(paths) == 0 {
		return
	}
	at := filepath.dir(file)
	for {
		for dir in ([]string{join_path(at, name), at}) {
			all := true
			for path in paths {
				all &&= os.is_directory(join_path(dir, path))
			}
			if all {
				return dir, true
			}
		}
		up := filepath.dir(at)
		if up == at || up == "." {
			return
		}
		at = up
	}
}

import_path :: proc(x: ^Explain, dir: string) -> string {
	for name, base in x.collections {
		if strings.has_prefix(dir, base) && len(dir) > len(base) {
			return fmt.aprintf("%s:%s", name, dir[len(base) + 1:])
		}
	}
	return dir
}

// Folders of the packages in `base`, `core` and `vendor`.
odin_packages :: proc(x: ^Explain) -> []string {
	if x.everywhere != nil {
		return x.everywhere
	}
	dirs: [dynamic]string
	for name in ([]string{"base", "core", "vendor"}) {
		append(&dirs, x.collections[name])
	}
	for i := 0; i < len(dirs); i += 1 {
		entries, err := os.read_all_directory_by_path(dirs[i], context.allocator)
		if err != nil {
			continue
		}
		slice.sort_by(entries, proc(a, b: os.File_Info) -> bool { return a.name < b.name })
		for entry in entries {
			if entry.type == .Directory && !strings.has_prefix(entry.name, "_") && !strings.has_prefix(entry.name, ".") {
				append(&dirs, join_path(dirs[i], entry.name))
			}
		}
	}
	x.everywhere = dirs[3:]
	return x.everywhere
}

Collection :: struct {
	name, path: string,
}

// Collections from the nearest ols.json above `dir`, the file that the language server reads.
ols_collections :: proc(dir: string) -> []Collection {
	Config :: struct {
		collections: []Collection,
	}
	at := dir
	for {
		if data, err := os.read_entire_file(join_path(at, "ols.json"), context.allocator); err == nil {
			config: Config
			if json.unmarshal(data, &config, allocator = context.allocator) != nil {
				return nil
			}
			for &c in config.collections {
				if !filepath.is_abs(c.path) {
					c.path = join_path(at, c.path)
				}
			}
			return config.collections
		}
		up := filepath.dir(at)
		if up == at || up == "." {
			return nil
		}
		at = up
	}
}

// Names the packages that end like the path that does not exist, or else the nearest package above it: `core:json`
// is `core:encoding/json`, and `core:os/os2` became `core:os`.
explain_no_package :: proc(x: ^Explain, e: Compile_Error, path: string) {
	library, _, rest := strings.partition(path, ":")
	if library not_in x.collections || rest == "" {
		return
	}
	found: [dynamic]string
	last := rest[strings.last_index_byte(rest, '/') + 1:]
	for dir in odin_packages(x) {
		if filepath.base(dir) == last && package_name(x, dir) != "" {
			append(&found, fmt.tprintf("import \"%s\"", import_path(x, dir)))
		}
	}
	if len(found) > 0 {
		add_help(x, e, "there is no %s; there is %s", path, strings.join(found[:], ", "))
		return
	}
	for up := strings.last_index_byte(rest, '/'); up > 0; up = strings.last_index_byte(rest, '/') {
		rest = rest[:up]
		dir := join_path(x.collections[library], rest)
		if package_name(x, dir) != "" {
			add_help(x, e, "there is no %s; there is import \"%s:%s\", its source is in %s", path, library, rest, dir)
			return
		}
	}
}

// Says which flag was missing: from ols.json, from the folders above the file, or else from a script there that passes it.
explain_collection :: proc(x: ^Explain, e: Compile_Error) {
	name := quoted(e.message, 0)
	for c in ols_collections(filepath.dir(e.file)) {
		if c.name == name {
			add_help(x, e, "pass -collection:%s=%s", name, c.path)
			return
		}
	}
	if base, ok := guess_collection(e.file, name); ok {
		add_help(x, e, "pass -collection:%s=%s", name, base)
		return
	}
	flag := fmt.tprintf("-collection:%s=", name)
	at := filepath.dir(e.file)
	for {
		entries, err := os.read_all_directory_by_path(at, context.allocator)
		if err != nil {
			return
		}
		for entry in entries {
			if !strings.has_suffix(entry.name, ".sh") && entry.name != "Makefile" && entry.name != "justfile" {
				continue
			}
			data, read_err := os.read_entire_file(join_path(at, entry.name), context.allocator)
			if read_err != nil {
				continue
			}
			if found := strings.index(string(data), flag); found >= 0 {
				rest := string(data)[found:]
				end := strings.index_any(rest, " \t\n)")
				add_help(x, e, "pass the flag that %s passes: %s", join_path(at, entry.name), rest[:end if end > 0 else len(rest)])
				return
			}
		}
		up := filepath.dir(at)
		if up == at || up == "." {
			return
		}
		at = up
	}
}
