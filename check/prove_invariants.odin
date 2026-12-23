package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:slice"
import "core:strings"

/*
Invariants of structs: comments `// invariant: 0 <= n && n <= len(items)` directly above a struct or on a line of their
own in it. They name its fields as they are.

They are short for contracts. For each parameter through which a procedure gets such a struct, the invariant is something
that it requires, and if it could have changed the struct, something that it ensures too. For each result it is something
that it ensures; if the last result is a bool, only when that is true. This goes on through fields, arrays and slices, but
not through pointers in them. A procedure that fills in a struct that is not one yet says so with `// makes: name`.
*/

Struct_Rules :: struct {
	c:       ^Check,
	lines:   [dynamic]int,
	texts:   [dynamic]string,
	problem: string,
}

@(private = "file")
Rule_Walk :: struct {
	all:     ^Prove,
	info:    ^PProc, // nil in a loop
	root:    string, // the parameter, result or variable it starts at
	shared:  bool, // what it is in can be reached by others too
	changes: bool, // only what is shared
	outer:   [dynamic]^PType,
	out:     ^[dynamic]Clause,
	problem: string,
}

collect_struct_rules :: proc(all: ^Prove, c: ^Check) {
	Found :: struct {
		all: ^Prove,
		c:   ^Check,
	}
	found := Found{all, c}
	each_constant(c, &found, proc(data: rawptr, name, value: ^ast.Expr) {
		found := (^Found)(data)
		type, is_struct := value.derived.(^ast.Struct_Type)
		if !is_struct {
			return
		}
		rules := Struct_Rules{c = found.c}
		read_struct_rules(found.all, &rules, type, name.pos.line)
		if len(rules.lines) == 0 {
			return
		}
		called := text_of(found.c, name)
		if type.poly_params != nil {
			rules.problem = fmt.aprintf("`%s` has an invariant and parameters, which the prover does not understand together", called)
		}
		if is_ambiguous(found.all, called) {
			rules.problem = fmt.aprintf("`%s` has an invariant, and there are two types of that name", called)
		}
		found.all.rules[called] = new_clone(rules)
	})
}

@(private = "file")
read_struct_rules :: proc(all: ^Prove, rules: ^Struct_Rules, type: ^ast.Struct_Type, first: int) {
	src := strings.split_lines(rules.c.file.src)
	defer delete(src)
	start := first
	for start > 1 {
		_, is_comment := all.comments[{rules.c, start - 1}]
		if !is_comment && !strings.has_prefix(strings.trim_space(src[start - 2]), "@") {
			break
		}
		start -= 1
	}
	for line in start ..= type.end.line {
		word, colon, rest := strings.partition(comment_at(all, rules.c, line), ":")
		if word == "invariant" && colon != "" {
			append(&rules.lines, line)
			append(&rules.texts, rest)
			all.used[{rules.c, line}] = true
		}
	}
}

// The compiler writes the name of a type without its package.
@(private = "file")
is_ambiguous :: proc(all: ^Prove, name: string) -> bool {
	seen := 0
	for e in all.types.sem.entities {
		if e.kind == .Type && e.name == name {
			seen += 1
		}
	}
	return seen > 1
}

// Adds what the invariants of the parameters and the results say to the contract of the procedure.
add_struct_rules :: proc(all: ^Prove, info: ^PProc, requires, ensures: ^[dynamic]Clause) {
	if len(all.rules) == 0 {
		return
	}
	for name in info.makes {
		if !is_param(info, name) {
			info.refused = fmt.aprintf("says `makes: %s`, which is not one of its parameters", name)
		}
	}
	for param in info.params {
		if param.entity < 0 || param.type == nil {
			continue
		}
		wrap := param.may_be_nil ? fmt.aprintf("%s != nil ==> ", param.name) : ""
		if !is_made(info, param.name) {
			add_rules_of(all, info, param.type, param.name, wrap, false, requires)
		}
		add_rules_of(all, info, param.type, param.name, wrap, true, ensures)
	}
	last := len(info.results) - 1
	has_ok := last > 0 && info.results[last].type != nil && info.results[last].type.kind == .Bool
	for result, i in info.results {
		if result.type == nil {
			continue
		}
		name := last == 0 ? "result" : fmt.aprintf("result%d", i)
		wrap := has_ok ? fmt.aprintf("result%d ==> ", last) : ""
		if result.type.kind == .Pointer {
			wrap = fmt.aprintf("%s%s != nil ==> ", wrap, name)
		}
		add_rules_of(all, info, result.type, name, wrap, false, ensures)
	}
}

@(private = "file")
is_param :: proc(info: ^PProc, name: string) -> bool {
	for param in info.params {
		if param.name == name {
			return true
		}
	}
	return false
}

@(private = "file")
is_made :: proc(info: ^PProc, name: string) -> bool {
	for made in info.makes {
		if made == name {
			return true
		}
	}
	return false
}

@(private = "file")
add_rules_of :: proc(all: ^Prove, info: ^PProc, type: ^PType, name, wrap: string, changes: bool, out: ^[dynamic]Clause) {
	w := Rule_Walk{all = all, info = info, root = name, changes = changes, out = out}
	walk_rules_from(&w, type, name, wrap)
	if w.problem != "" && info.refused == "" {
		info.refused = fmt.aprintf("cannot be proved: %s", w.problem)
	}
}

@(private = "file")
walk_rules_from :: proc(w: ^Rule_Walk, type: ^PType, name, wrap: string) {
	if type.kind != .Pointer {
		walk_rules(w, type, name, wrap)
		return
	}
	w.shared = true
	walk_rules(w, type.elem, type.elem.kind == .Struct ? name : fmt.aprintf("%s^", name), wrap)
}

// What the invariants say about a variable as it is now, for the guesses about loops.
rules_of_variable :: proc(all: ^Prove, type: ^PType, name: string) -> []Clause {
	out: [dynamic]Clause
	w := Rule_Walk{all = all, root = name, out = &out}
	walk_rules_from(&w, type, name, type.kind == .Pointer ? fmt.aprintf("%s != nil ==> ", name) : "")
	return w.problem == "" ? out[:] : {}
}

@(private = "file")
walk_rules :: proc(w: ^Rule_Walk, type: ^PType, place, wrap: string) {
	#partial switch type.kind {
	case .Struct:
		for outer in w.outer {
			if outer == type {
				return
			}
		}
		append(&w.outer, type)
		add_rules(w, type, place, wrap)
		for field in type.fields {
			walk_rules(w, field.type, fmt.aprintf("%s.%s", place, field.name), wrap)
		}
		pop(&w.outer)
	case .Array:
		if type.index != nil {
			members, _ := slice.map_keys(type.index.members)
			slice.sort(members)
			for member in members {
				walk_rules(w, type.elem, fmt.aprintf("%s[.%s]", place, member), wrap)
			}
			return
		}
		walk_elements(w, type, place, wrap, fmt.aprintf("%d", type.count))
	case .Slice:
		if type.string_like {
			return
		}
		shared := w.shared
		w.shared = true
		walk_elements(w, type, place, wrap, fmt.aprintf("len(%s)", place))
		w.shared = shared
	}
}

@(private = "file")
walk_elements :: proc(w: ^Rule_Walk, type: ^PType, place, wrap, count: string) {
	each := fmt.aprintf("each%s%d", w.root == "each" ? "_" : "", strings.count(wrap, "forall each") + 1)
	defer delete(each)
	walk_rules(w, type.elem, fmt.aprintf("%s[%s]", place, each), fmt.aprintf("%sforall %s in 0..<%s: ", wrap, each, count))
}

@(private = "file")
add_rules :: proc(w: ^Rule_Walk, type: ^PType, place, wrap: string) {
	rules, has_rules := w.all.rules[type.name]
	if !has_rules || w.changes && !w.shared {
		return
	}
	if rules.problem != "" {
		w.problem = rules.problem
		return
	}
	for text, i in rules.texts {
		said := about_place(text, type, place, w.root)
		said = wrap == "" ? said : fmt.aprintf("%s(%s)", wrap, said)
		clause, problem := make_clause(rules.c, rules.lines[i], said)
		if problem != nil {
			w.problem = fmt.aprintf("the invariant of `%s` on line %d cannot be read: %s", type.name, rules.lines[i], problem.?)
			return
		}
		clause.c, clause.of = rules.c, type.name
		append(w.out, clause)
	}
}

// Writes the place before each field that is named. A variable of a quantifier hides a field of the same name, and gets
// another name if it would hide the place.
@(private = "file")
about_place :: proc(text: string, type: ^PType, place, root: string) -> string {
	end := find_top(text, "//")
	s := strings.trim_space(end < 0 ? text : text[:end])
	bound: map[string]bool
	b := strings.builder_make()
	in_names := false
	for at := 0; at < len(s); {
		if s[at] == '"' || s[at] == '\'' || s[at] == '`' {
			stop := after_quote(s, at)
			strings.write_string(&b, s[at:stop])
			at = stop
			continue
		}
		stop := at
		for stop < len(s) && is_letter(s[stop]) {
			stop += 1
		}
		if stop == at {
			strings.write_byte(&b, s[at])
			at += 1
			continue
		}
		word := s[at:stop]
		is_member := at > 0 && s[at - 1] == '.' && !(at > 1 && s[at - 2] == '.')
		switch {
		case is_member:
			strings.write_string(&b, word)
		case word == "forall" || word == "exists":
			in_names = true
			strings.write_string(&b, word)
		case in_names && word == "in":
			in_names = false
			strings.write_string(&b, word)
		case in_names || bound[word]:
			bound[word] = true
			fmt.sbprintf(&b, word == root || strings.has_prefix(word, "each") ? "%s_0" : "%s", word)
		case has_field(type, word):
			fmt.sbprintf(&b, "%s.%s", place, word)
		case:
			strings.write_string(&b, word)
		}
		at = stop
	}
	return strings.to_string(b)
}

@(private = "file")
after_quote :: proc(s: string, start: int) -> int {
	at := start + 1
	for at < len(s) && s[at] != s[start] {
		at += s[at] == '\\' && s[start] != '`' ? 2 : 1
	}
	return min(at + 1, len(s))
}

@(private = "file")
has_field :: proc(type: ^PType, name: string) -> bool {
	for field in type.fields {
		if field.name == name {
			return true
		}
	}
	return false
}
