/*
An index of what packages declare, read straight from their source text.

explain.odin looks names up in it while the code being written does not compile, so nothing here needs the compiler's
own export. Only declarations at the top level count, and those inside a `foreign` or `when` block.
*/
package odin_lint

import "core:os"
import "core:path/filepath"
import "core:slice"
import "core:strings"

Decl :: struct {
	name:    string,
	text:    string, // the declaration without its body, on one line
	params:  string, // of a procedure, else ""
	file:    string,
	line:    int,
	private: bool,
	kind:    Decl_Kind,
}

Decl_Kind :: enum {
	Other,
	Procedure,
	Group,
	Struct,
	Enum,
}

// Packages by folder, each read the first time it is asked for.
Index :: struct {
	packages: map[string][]Decl,
}

// Every declaration in the package in `dir`, except those in files for another system.
declarations :: proc(index: ^Index, dir: string) -> []Decl {
	if known, ok := index.packages[dir]; ok {
		return known
	}
	found: [dynamic]Decl
	entries, err := os.read_all_directory_by_path(dir, context.allocator)
	if err == nil {
		slice.sort_by(entries, proc(a, b: os.File_Info) -> bool { return a.name < b.name })
		for entry in entries {
			if entry.type == .Directory || !strings.has_suffix(entry.name, ".odin") || is_for_other_system(entry.name) {
				continue
			}
			path := join_path(dir, entry.name)
			if data, read_err := os.read_entire_file(path, context.allocator); read_err == nil {
				scan_declarations(string(data), path, &found)
			}
		}
	}
	index.packages[dir] = found[:]
	return found[:]
}

find_declaration :: proc(index: ^Index, dir, name: string) -> (decl: Decl, ok: bool) {
	for d in declarations(index, dir) {
		if d.name == name {
			return d, true
		}
	}
	return {}, false
}

join_path :: proc(parts: ..string) -> string {
	path, _ := filepath.join(parts, context.allocator) // it fails only without memory, and main has an arena
	return path
}

is_for_other_system :: proc(file: string) -> bool {
	stem := strings.trim_suffix(strings.trim_suffix(file, ".odin"), "_test")
	SYSTEMS :: []string{"windows", "darwin", "linux", "freebsd", "openbsd", "netbsd", "haiku", "wasi", "js", "orca", "freestanding", "essence"}
	parts := strings.split(stem, "_")
	for part in parts[1:] {
		for system in SYSTEMS {
			if part == system && !strings.equal_fold(system, ODIN_OS_STRING) {
				return true
			}
		}
	}
	return false
}

scan_declarations :: proc(src, file: string, found: ^[dynamic]Decl) {
	in_block, private, file_private: bool
	line := 1
	for at := 0; at < len(src); line += 1 {
		end := strings.index_byte(src[at:], '\n')
		next := len(src) if end < 0 else at + end + 1
		text := strings.trim_right(src[at:next], "\r\n")
		defer at = next

		if strings.has_prefix(text, "#+private") || strings.has_prefix(text, "#+ private") {
			file_private = true
		}
		body := text
		if in_block && strings.has_prefix(text, "\t") {
			body = text[1:]
		}
		if len(body) == 0 || body[0] == '\t' || body[0] == ' ' {
			continue
		}
		if len(body) == len(text) && body[0] != '}' && body[0] != '@' && body[0] != '/' {
			in_block = strings.has_prefix(body, "foreign ") || strings.has_prefix(body, "when ")
		}
		if body[0] == '@' {
			private ||= strings.contains(body, "private")
			// An attribute may share the line with what it is about.
			close := strings.index(body, ") ")
			if close < 0 {
				continue
			}
			body = strings.trim_left_space(body[close + 2:])
		}
		name := leading_name(body)
		rest := strings.trim_left_space(body[len(name):])
		if name == "" || !strings.has_prefix(rest, ":") {
			if body[0] != '/' {
				private = false
			}
			continue
		}
		start := next - len(src[at:next]) + (len(text) - len(body))
		decl := read_declaration(src[start:], name)
		decl.file, decl.line, decl.private = file, line, private || file_private
		append(found, decl)
		private = false
	}
}

leading_name :: proc(s: string) -> string {
	for i in 0 ..< len(s) {
		if !is_name_byte(s[i]) || (i == 0 && s[i] >= '0' && s[i] <= '9') {
			return s[:i]
		}
	}
	return s
}

is_name_byte :: proc(b: u8) -> bool {
	switch b {
	case 'a' ..= 'z', 'A' ..= 'Z', '0' ..= '9', '_':
		return true
	case:
		return b >= 0x80
	}
}

// Reads the declaration that `src` starts with: a procedure up to its body, a type or group up to its closing brace,
// anything else up to the end of the line.
read_declaration :: proc(src, name: string) -> (decl: Decl) {
	decl.name = name
	value := src[len(name):]
	value = strings.trim_left(value, " \t:")
	for strings.has_prefix(value, "#") {
		// #force_inline and the like
		_, _, value = strings.partition(value, " ")
	}
	keyword := leading_name(value)
	switch keyword {
	case "proc":
		decl.kind = .Procedure
		if strings.has_prefix(strings.trim_left_space(value[len(keyword):]), "{") {
			decl.kind = .Group
		}
	case "struct":
		decl.kind = .Struct
	case "enum":
		decl.kind = .Enum
	}
	keeps_braces := decl.kind != .Procedure

	b := strings.builder_make()
	depth := 0
	params_from := -1
	scan: for i := 0; i < len(src); i += 1 {
		ch := src[i]
		switch ch {
		case '/':
			if strings.has_prefix(src[i:], "//") {
				skip := strings.index_byte(src[i:], '\n')
				if skip < 0 {
					break scan
				}
				i += skip - 1
				continue
			}
		case '"', '`', '\'':
			close := i + 1
			for close < len(src) && src[close] != ch {
				close += 2 if src[close] == '\\' && ch != '`' else 1
			}
			strings.write_string(&b, src[i:min(close + 1, len(src))])
			i = close
			continue
		case '{':
			if depth == 0 && !keeps_braces {
				break scan
			}
			depth += 1
		case '(', '[':
			if depth == 0 && ch == '(' && params_from < 0 && decl.kind == .Procedure {
				params_from = strings.builder_len(b) + 1
			}
			depth += 1
		case ')', ']', '}':
			depth -= 1
			if depth == 0 && ch == ')' && params_from >= 0 && decl.params == "" {
				decl.params = strings.clone(strings.to_string(b)[params_from:])
			}
			if depth < 0 {
				break scan
			}
		case '\n':
			if depth == 0 {
				break scan
			}
			strings.write_byte(&b, ' ')
			continue
		case '\t', '\r':
			strings.write_byte(&b, ' ')
			continue
		}
		strings.write_byte(&b, ch)
	}
	// One space where the source had a run of them.
	decl.text = strings.join(strings.fields(strings.trim_suffix(strings.trim_space(strings.to_string(b)), "---")), " ")
	return
}

// How alike two names are, from 0 to 1: by the words they share, or by their letters when they are a typo or an ending apart.
likeness :: proc(a, b: string) -> f32 {
	if strings.equal_fold(a, b) {
		return 1
	}
	la, lb := strings.to_lower(a), strings.to_lower(b)
	longest := max(len(la), len(lb))
	distance, _ := strings.levenshtein_distance(la, lb) // as above, only memory can fail it
	by_letter := 1 - f32(distance) / f32(longest)
	// A name cut short, or one with an ending too many.
	if by_letter >= 0.6 && (strings.has_prefix(la, lb) || strings.has_prefix(lb, la)) {
		by_letter = max(by_letter, 0.75)
	}
	wa, wb := strings.split(la, "_"), strings.split(lb, "_")
	shared := 0
	for w in wa {
		if w != "" && slice.contains(wb, w) {
			shared += 1
		}
	}
	by_word := 2 * f32(shared) / f32(len(wa) + len(wb))
	return max(by_word, by_letter if by_letter >= 0.75 else 0)
}

// The names in `decls` closest to `name`, best first.
closest :: proc(decls: []Decl, name: string, at_least: f32, most: int) -> []Decl {
	Scored :: struct {
		decl:  Decl,
		score: f32,
	}
	scored: [dynamic]Scored
	for d in decls {
		if score := likeness(d.name, name); score >= at_least && !d.private {
			append(&scored, Scored{d, score})
		}
	}
	slice.stable_sort_by(scored[:], proc(a, b: Scored) -> bool { return a.score > b.score })
	out: [dynamic]Decl
	for s in scored[:min(most, len(scored))] {
		append(&out, s.decl)
	}
	return out[:]
}
