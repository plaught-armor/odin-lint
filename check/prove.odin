package odin_lint

import "core:fmt"
import "core:odin/ast"
import tf "core:odin/tool-format"
import "core:odin/tokenizer"
import "core:os"
import "core:strings"

/*
`-prove`: proves procedures correct, for every input and not only for those that a test tries.

	// requires: 0 <= i && i < len(items)
	// ensures: result == old(items[i])

directly above a procedure say what a caller must see to and what it gets for it. `// prove` alone asks only that
nothing can go wrong inside: no index out of range, no nil pointer, no overflow, no division by zero, no failing
assert. A caller is checked against the contract, not against the code behind it. A procedure without a contract is
run in place of the call.

What is not proved is reported, with values for which it goes wrong if the solver has any. What the prover does not
understand is reported too: it never passes over something in silence.

Not covered: that a loop ends, running out of memory, other threads, and memory that is used after it was freed (that
is `-strict`). Trusted: the compiler, z3, and that `fmt`, `log`, `math` and `time` change nothing here.
*/

PROVE :: "prove"
MOST_ROUNDS :: 12

PParam :: struct {
	name:       string,
	entity:     i32, // -1 if it has no name
	type:       ^PType,
	default:    ^ast.Expr,
	variadic:   bool, // takes any number of arguments
	may_be_nil: bool, // the procedure looks whether it is
}

PProc :: struct {
	name:     string,
	entity:   i32,
	c:        ^Check,
	decl:     ^ast.Value_Decl,
	lit:      ^ast.Proc_Lit,
	marked:   bool, // the author wants it proved, and callers go by its contract
	wraps:    bool, // all integer arithmetic in it may wrap around
	refused:  string, // why it cannot be proved
	requires: []Clause,
	expects:  []Clause, // what callers must see to: `requires` and the asserts it starts with
	ensures:  []Clause,
	makes:    []string, // parameters that need not keep the invariants of their structs yet
	leading:  map[^ast.Call_Expr]bool, // the asserts it starts with
	params:   []PParam,
	variadic: int, // the parameter that takes any number of arguments, 0 when that one does not
	results:  []PParam,
	effects:  Effects,
}

Comment_At :: struct {
	file: ^Check,
	line: int,
}

// Where the value of a constant is written.
Constant_At :: struct {
	c:     ^Check,
	value: ^ast.Expr,
}

Prove :: struct {
	checks:   []Check,
	types:    PTypes,
	folder:   string, // for the scripts
	library:  string, // where Odin's own packages are
	solver:   string,
	solver_id: string, // tells one solver from another
	answers:  string, // the folder of the answers that are kept
	boxed:    map[i32]bool, // variables whose address is taken
	aliases:  map[i32]Write, // of `for &x in`
	parts:    map[i32]Part_Name, // of `x := &g.size[i]`
	by_name:  map[string][dynamic]i32,
	comments: map[Comment_At]string, // comments that have a line to themselves
	used:     map[Comment_At]bool, // contracts and invariants that belong to something
	constants: map[i32]Constant_At,
	rules:    map[string]^Struct_Rules, // by the name of the struct
	procs:    map[i32]^PProc,
	order:    [dynamic]^PProc,
}

run_prove :: proc(sem: ^tf.Semantics, folder: string, everything: bool) -> []Finding {
	all := new(Prove)
	all.folder = folder
	all.solver = os.get_env("Z3", context.allocator)
	if all.solver == "" {
		all.solver = "z3"
	}
	if err := os.make_directory(folder); err != nil && !os.exists(folder) {
		fail("cannot make the folder", folder, err)
	}
	all.solver_id = solver_id(all.solver)
	make_answers(all)
	load_prove(all, sem)
	todo: [dynamic]^PProc
	for info in all.order {
		if info.marked || everything {
			append(&todo, info)
		}
	}
	provers := prove_procs(all, todo[:])
	if everything {
		print_all(provers)
		return {}
	}
	proved := 0
	for p in provers {
		if report_proof(p) {
			proved += 1
		}
	}
	report_strays(all, todo[:])
	fmt.eprintfln("odin-lint: proved %d of %d procedures", proved, len(provers))
	findings: [dynamic]Finding
	for c in all.checks {
		append(&findings, ..c.findings[:])
	}
	return findings[:]
}

@(private = "file")
load_prove :: proc(all: ^Prove, sem: ^tf.Semantics) {
	checks: [dynamic]Check
	for &exported in sem.exported {
		if strings.has_suffix(sem.files[exported.file], "_test.odin") {
			continue
		}
		c, ok := load_file(sem, &exported)
		if !ok {
			fail("cannot parse", sem.files[exported.file])
		}
		c.rule = PROVE
		append(&checks, c)
	}
	all.checks = checks[:]
	spelled: map[i32]string
	for &c in all.checks {
		collect_long_structs(&c, &spelled)
		collect_constants(all, &c)
	}
	ptypes_init(&all.types, sem, spelled)
	all.library = library_folder(all, sem.files)
	for &e, i in sem.entities {
		// The compiler gives the variable of `for &x in` a package, as if it were a package variable.
		for &c in all.checks {
			if e.kind == .Variable && e.pkg != "" && shared_is_inside(&c, &e) {
				e.pkg = ""
			}
		}
		if e.pkg == "" || e.name == "" {
			continue
		}
		if e.name not_in all.by_name {
			all.by_name[e.name] = {}
		}
		append(&all.by_name[e.name], i32(i))
	}
	for &c in all.checks {
		collect_comments(all, &c)
		collect_boxed(all, &c)
	}
	for &c in all.checks {
		collect_parts(all, &c)
		collect_prove_procs(all, &c)
		collect_struct_rules(all, &c)
	}
	for info in all.order {
		read_contract(all, info)
	}
	settle_effects(all)
}

// Writes out the structs that the compiler only gives the number of fields of.
@(private = "file")
collect_long_structs :: proc(c: ^Check, spelled: ^map[i32]string) {
	Found :: struct {
		c:       ^Check,
		spelled: ^map[i32]string,
	}
	found := Found{c, spelled}
	each_constant(c, &found, proc(data: rawptr, name, value: ^ast.Expr) {
		found := (^Found)(data)
		type, is_struct := value.derived.(^ast.Struct_Type)
		index := entity_at(found.c, name.pos.offset)
		if is_struct && strings.has_suffix(entity_type(found.c, index), SHORTENED) {
			found.spelled[index] = struct_text(found.c, type)
		}
	})
}

// A struct as the compiler writes it, or "" if it is no plain one.
@(private = "file")
struct_text :: proc(c: ^Check, type: ^ast.Struct_Type) -> string {
	if type.is_packed || type.is_raw_union || type.poly_params != nil || type.fields == nil {
		return ""
	}
	b := strings.builder_make()
	strings.write_string(&b, "struct {")
	for field in type.fields.list {
		for name in field.names {
			text := entity_type(c, entity_at(c, name.pos.offset))
			if text == "" {
				return ""
			}
			fmt.sbprintf(&b, "%s: %s, ", text_of(c, name), text)
		}
	}
	strings.write_string(&b, "}")
	return strings.to_string(b)
}

@(private = "file")
collect_constants :: proc(all: ^Prove, c: ^Check) {
	Found :: struct {
		all: ^Prove,
		c:   ^Check,
	}
	found := Found{all, c}
	each_constant(c, &found, proc(data: rawptr, name, value: ^ast.Expr) {
		found := (^Found)(data)
		if index := entity_at(found.c, name.pos.offset); index >= 0 {
			found.all.constants[index] = {found.c, value}
		}
	})
}

// Calls `see` for every `name :: value`.
each_constant :: proc(c: ^Check, data: rawptr, see: proc(data: rawptr, name, value: ^ast.Expr)) {
	Seer :: struct {
		data: rawptr,
		see:  proc(data: rawptr, name, value: ^ast.Expr),
	}
	seer := Seer{data, see}
	visit := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node == nil {
				return nil
			}
			seer := (^Seer)(v.data)
			if decl, ok := node.derived.(^ast.Value_Decl); ok && !decl.is_mutable && len(decl.names) == len(decl.values) {
				for name, i in decl.names {
					seer.see(seer.data, name, decl.values[i])
				}
			}
			return v
		},
		data = &seer,
	}
	for decl in c.file.decls {
		ast.walk(&visit, decl)
	}
}

@(private = "file")
collect_comments :: proc(all: ^Prove, c: ^Check) {
	for group in c.file.comments {
		for token in group.list {
			if !strings.has_prefix(token.text, "//") {
				continue
			}
			start := token.pos.offset - (token.pos.column - 1)
			if strings.trim_space(c.file.src[start:token.pos.offset]) == "" || strings.contains(token.text, WRAPS_MARK) {
				all.comments[{c, token.pos.line}] = strings.trim_space(token.text[2:])
			}
		}
	}
}

comment_at :: proc(all: ^Prove, c: ^Check, line: int) -> string {
	return all.comments[{c, line}]
}

@(private = "file")
Boxing :: struct {
	all:   ^Prove,
	c:     ^Check,
	grown: map[^ast.Expr]bool, // `&x` that only goes to `append` and the like
}

// Finds the variables that are reached through pointers or slices too, and so have to live in a heap.
@(private = "file")
collect_boxed :: proc(all: ^Prove, c: ^Check) {
	b := Boxing{all = all, c = c}
	visit := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node == nil {
				return nil
			}
			b := (^Boxing)(v.data)
			#partial switch n in node.derived {
			case ^ast.Call_Expr:
				callee, known := callee_of(b.c, n)
				if known && callee.pkg == "runtime" && len(n.args) > 0 {
					switch callee.called {
					case "append", "pop", "clear":
						b.grown[n.args[0]] = true
					}
				}
			case ^ast.Unary_Expr:
				if n.op.kind == .And && !b.grown[n] {
					box_root(b, n.expr)
				}
			case ^ast.Slice_Expr:
				if is_array_expr(b, n.expr) {
					box_root(b, n.expr)
				}
			}
			return v
		},
		data = &b,
	}
	for decl in c.file.decls {
		ast.walk(&visit, decl)
	}
}

// The type of an expression with the names of types looked through, as `Row :: [4]int` is an array.
@(private = "file")
is_array_expr :: proc(b: ^Boxing, e: ^ast.Expr) -> bool {
	type := ptype_of(&b.all.types, type_of(b.c, e))
	return type != nil && type.kind == .Array
}

@(private = "file")
box_root :: proc(b: ^Boxing, e: ^ast.Expr) {
	#partial switch n in e.derived {
	case ^ast.Paren_Expr:
		box_root(b, n.expr)
	case ^ast.Ident:
		if index := entity_at(b.c, n.pos.offset); index >= 0 {
			b.all.boxed[index] = true
		}
	case ^ast.Selector_Expr:
		if !is_pointer(type_of(b.c, n.expr)) {
			box_root(b, n.expr)
		}
	case ^ast.Index_Expr:
		if is_array_expr(b, n.expr) {
			box_root(b, n.expr)
		}
	case ^ast.Matrix_Index_Expr:
		if !is_pointer(type_of(b.c, n.expr)) {
			box_root(b, n.expr)
		}
	}
}

@(private = "file")
collect_prove_procs :: proc(all: ^Prove, c: ^Check) {
	Visit :: struct {
		all: ^Prove,
		c:   ^Check,
	}
	k := Visit{all, c}
	visit := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node == nil {
				return nil
			}
			k := (^Visit)(v.data)
			if n, is_range := node.derived.(^ast.Range_Stmt); is_range {
				outer_alias(k.all, k.c, n)
			}
			decl, is_decl := node.derived.(^ast.Value_Decl)
			if !is_decl || decl.is_mutable || is_inactive(k.c, node) {
				return v
			}
			for value, i in decl.values {
				lit, is_lit := value.derived.(^ast.Proc_Lit)
				if is_lit && lit.body != nil && i < len(decl.names) {
					add_prove_proc(k.all, k.c, decl, lit, decl.names[i])
				}
			}
			return v
		},
		data = &k,
	}
	for decl in c.file.decls {
		ast.walk(&visit, decl)
	}
}

@(private = "file")
add_prove_proc :: proc(all: ^Prove, c: ^Check, decl: ^ast.Value_Decl, lit: ^ast.Proc_Lit, name: ^ast.Expr) {
	index := entity_at(c, name.pos.offset)
	if index < 0 || index in all.procs {
		return
	}
	info := new(PProc)
	info^ = {name = text_of(c, name), entity = index, c = c, decl = decl, lit = lit}
	all.procs[index] = info
	append(&all.order, info)
	generic := false
	if lit.type.generic || len(lit.where_clauses) > 0 {
		generic = true
	}
	texts := results_of(entity_type(c, index))
	info.params = prove_params(all, info, lit.type.params, nil, &generic)
	info.results = prove_params(all, info, lit.type.results, texts, &generic)
	if generic {
		info.refused = "is generic, which the prover does not know"
	}
	for &param in info.params {
		param.may_be_nil = param.type != nil && param.type.kind == .Pointer && is_compared_to_nil(lit.body, param.name)
	}
}

// Reads the parameters, or the results, whose types are in `texts` too as they need no names.
@(private = "file")
prove_params :: proc(all: ^Prove, info: ^PProc, list: ^ast.Field_List, texts: []string, generic: ^bool) -> []PParam {
	params: [dynamic]PParam
	if list == nil {
		return nil
	}
	for field in list.list {
		if .Using in field.flags {
			info.refused = "has a `using` parameter, which the prover does not know"
		}
		variadic := false
		if field.type != nil {
			_, variadic = field.type.derived.(^ast.Ellipsis)
		}
		for name in field.names {
			if _, is_poly := name.derived.(^ast.Poly_Type); is_poly {
				generic^ = true
			}
			param := PParam{name = text_of(info.c, name), entity = entity_at(info.c, name.pos.offset), default = field.default_value}
			text := entity_type(info.c, param.entity)
			if len(params) < len(texts) {
				text = texts[len(params)]
			}
			if variadic {
				param.variadic, info.variadic = true, len(params)
				text = strings.has_prefix(text, "[]") ? text : fmt.aprintf("[]%s", strings.trim_prefix(text, ".."))
			}
			param.type = ptype_of(&all.types, text)
			if param.name == "_" || param.entity < 0 {
				param.name, param.entity = "", -1
			} else if all.boxed[param.entity] && texts == nil {
				info.refused = fmt.aprintf("takes the address of its parameter `%s`", param.name)
			}
			append(&params, param)
		}
		if len(field.names) == 0 && len(params) < len(texts) {
			append(&params, PParam{entity = -1, type = ptype_of(&all.types, texts[len(params)])})
		}
	}
	return params[:]
}

@(private = "file")
is_compared_to_nil :: proc(body: ^ast.Stmt, name: string) -> bool {
	Search :: struct {
		name:  string,
		found: bool,
	}
	s := Search{name = name}
	visit := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			if node == nil {
				return nil
			}
			s := (^Search)(v.data)
			if n, ok := node.derived.(^ast.Binary_Expr); ok && (n.op.kind == .Cmp_Eq || n.op.kind == .Not_Eq) {
				a, _ := ast.unparen_expr(n.left).derived.(^ast.Ident)
				b, _ := ast.unparen_expr(n.right).derived.(^ast.Ident)
				if a != nil && b != nil && (a.name == s.name && b.name == "nil" || b.name == s.name && a.name == "nil") {
					s.found = true
				}
			}
			return v
		},
		data = &s,
	}
	ast.walk(&visit, body)
	return s.found
}

@(private = "file")
run_one :: proc(all: ^Prove, info: ^PProc, dropped: map[string]bool, guessing: bool) -> ^Prover {
	p := new(Prover)
	p^ = {all = all, types = &all.types, info = info, c = info.c, dropped = dropped, guessing = guessing}
	p.spec_pos = info.lit.pos
	p.state.pc = "true"
	if info.refused != "" {
		refuse_proof(p, info.lit, "it %s", info.refused)
		return p
	}
	p.state.next = unknown_term(p, "Int", "next")
	p.first_next = p.state.next
	fact(p, fmt.aprintf("(< 0 %s)", p.state.next))
	for param in info.params {
		if param.entity < 0 {
			continue
		}
		v := unknown_val(p, param.type, param.name)
		p.state.vars[param.entity] = v
		append(&p.names, PName{name = param.name, entity = param.entity})
		if param.type.kind == .Pointer && !param.may_be_nil {
			fact(p, fmt.aprintf("(not (= (p_obj %s) 0))", v.term))
		}
	}
	p.old = copy_pstate(p.state)
	for clause in info.requires {
		fact(p, clause_term(p, clause))
	}
	if len(info.expects) > 0 {
		terms := strings.builder_make()
		for clause in info.expects {
			fmt.sbprintf(&terms, " %s", clause_term(p, clause))
		}
		q := Question{kind = .Sane, c = p.c, pos = info.expects[0].pos, text = "what the procedure requires can never hold"}
		ask(p, q, fmt.aprintf("(and%s)", strings.to_string(terms)))
	}
	p.old = copy_pstate(p.state)
	run_body(p, new_frame(p, info))
	if len(p.questions) > 0 && p.refused == "" {
		// From facts that contradict each other anything follows, so a proof that rests on them says nothing.
		p.state.pc, p.state.dead = "true", false
		text := "what the prover knows here contradicts itself, so it proves nothing: a contract that this procedure calls may be wrong"
		ask(p, {kind = .Sane, c = p.c, pos = info.lit.pos, text = text}, "true")
	}
	return p
}


/*
Proves the procedures, each at its own pace. First only the guesses about loops are asked, and those that do not hold are
dropped, until all that are left hold together. Then they are taken as given and the real questions are asked.
*/
@(private = "file")
prove_procs :: proc(all: ^Prove, todo: []^PProc) -> []^Prover {
	provers := make([]^Prover, len(todo))
	jobs: [dynamic]Job
	for info, i in todo {
		job := Job{info = info, at = i, guessing = true}
		if next_question(all, &job) {
			append(&jobs, job)
		} else {
			provers[i] = job.p
		}
	}
	solve_jobs(all, &jobs, provers)
	return provers
}

// Readies what the solver is asked next about the procedure. No if nothing is left to ask.
next_question :: proc(all: ^Prove, job: ^Job) -> bool {
	if job.guessing {
		job.p = run_one(all, job.info, job.dropped, true)
		if job.p.refused == "" && len(job.p.questions) > 0 {
			job.pass = has_floats(job.p) ? .Abstract : .Exact
			return true
		}
		job.guessing = false
	}
	job.p = run_one(all, job.info, job.dropped, false)
	job.pass = has_floats(job.p) ? .Abstract : .Exact
	return job.p.refused == "" && len(job.p.questions) > 0
}

// Takes in what the solver answered. No if that was the last of the procedure.
after_answers :: proc(all: ^Prove, job: ^Job) -> bool {
	if job.guessing {
		job.guessing = false
		for q in job.p.questions {
			if q.answer != .Proved || job.round == MOST_ROUNDS - 1 {
				job.dropped[q.key] = true
				job.guessing = true
			}
		}
		job.guessing &&= job.round < MOST_ROUNDS - 1
		job.round += 1
		return next_question(all, job)
	}
	if job.pass == .Exact {
		return false
	}
	// What is open without knowing floats is asked once more. Guesses are not: a loop that needs such a one is rare.
	open := false
	for &q in job.p.questions {
		if q.answer != .Proved {
			q.answer, q.example = .None, ""
			open = true
		}
	}
	job.pass = .Exact
	return open
}

@(private = "file")
has_failed :: proc(q: Question) -> bool {
	return q.kind == .Sane ? q.answer == .Proved : q.answer != .Proved
}

@(private = "file")
failure_text :: proc(q: Question) -> string {
	switch q.answer {
	case .Refuted:
		return q.example == "" ? q.text : fmt.aprintf("%s, for example with %s", q.text, q.example)
	case .None, .Unknown:
		return fmt.aprintf("%s: the solver could not decide it", q.text)
	case .Proved:
	}
	return q.text
}

// Reports what is not proved. True if all is.
@(private = "file")
report_proof :: proc(p: ^Prover) -> bool {
	if p.refused != "" {
		report(p.refused_c, p.refused_pos, "cannot prove `%s`: %s", p.info.name, p.refused)
		return false
	}
	if p.complaint != "" {
		report(p.c, p.info.lit.pos, "cannot prove `%s`: the solver did not understand odin-lint, which is a bug in it: %s", p.info.name, p.complaint)
		return false
	}
	good := true
	for q in p.questions {
		if has_failed(q) && (good || q.kind != .Sane) {
			report(q.c, q.pos, "%s", failure_text(q))
			good = false
		}
	}
	return good
}

// For `-prove:all`: one line for each procedure.
@(private = "file")
print_all :: proc(provers: []^Prover) {
	proved, failed, refused := 0, 0, 0
	for p in provers {
		where_ := fmt.aprintf("%s:%d: %s", p.c.file.fullpath, p.info.lit.pos.line, p.info.name)
		if p.refused != "" {
			refused += 1
			fmt.printfln("%s: not understood: line %d: %s", where_, p.refused_pos.line, p.refused)
			continue
		}
		bad := p.complaint != ""
		if bad {
			fmt.printfln("%s: SOLVER: %s", where_, p.complaint)
		}
		for q in p.questions {
			if has_failed(q) && !(bad && q.kind == .Sane) {
				bad = true
				fmt.printfln("%s: line %d: %s", where_, q.pos.line, failure_text(q))
			}
		}
		if bad {
			failed += 1
		} else {
			proved += 1
			fmt.printfln("%s: proved, %d questions", where_, len(p.questions))
		}
	}
	fmt.printfln("%d proved, %d not proved, %d not understood, of %d", proved, failed, refused, len(provers))
}

// A contract that belongs to nothing would be a promise that nobody checks.
@(private = "file")
report_strays :: proc(all: ^Prove, todo: []^PProc) {
	for at, text in all.comments {
		if all.used[at] {
			continue
		}
		pos := tokenizer.Pos{offset = line_start(at.file, at.line), line = at.line, column = 1}
		word, _, _ := strings.partition(text, ":")
		switch word {
		case "requires", "ensures", "makes":
			if text != word {
				report(at.file, pos, "`%s:` is not directly above a procedure, so nothing checks it", word)
			}
		case "require", "ensure", "invariants":
			if text != word {
				report(at.file, pos, "`%s:` is not a word of the prover, which knows `requires:`, `ensures:`, `makes:` and `invariant:`", word)
			}
		case "invariant":
			if text != word && !is_in_procedure(all, at) {
				report(at.file, pos, "`invariant:` is not directly above a struct or in it, so nothing checks it")
			}
			for info in todo {
				if text != word && info.c == at.file && info.lit.pos.line <= at.line && at.line <= info.lit.end.line {
					report(at.file, pos, "`invariant:` is not directly above a loop or first in its body, so nothing checks it")
				}
			}
		}
	}
}

@(private = "file")
is_in_procedure :: proc(all: ^Prove, at: Comment_At) -> bool {
	for info in all.order {
		if info.c == at.file && info.lit.pos.line <= at.line && at.line <= info.lit.end.line {
			return true
		}
	}
	return false
}

@(private = "file")
line_start :: proc(c: ^Check, line: int) -> int {
	at := 0
	for _ in 1 ..< line {
		next := strings.index_byte(c.file.src[at:], '\n')
		if next < 0 {
			break
		}
		at += next + 1
	}
	return at
}
