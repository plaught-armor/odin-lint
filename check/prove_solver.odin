package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:os"
import "core:strconv"
import "core:strings"
import "core:time"

/*
What is asked of the solver, and how its answers are read.

Every procedure becomes one script for z3. A question is "can this go wrong here?", asked with everything known at that
place. "unsat" means it cannot; "sat" comes with the values for which it can. After its question a condition is taken
as given, since a run that gets further has passed it.
*/

Question_Kind :: enum {
	Safety, // the program must not do this
	Contract, // written by the author
	Guess, // about a loop, made by the prover; a wrong one is dropped without a word
	Sane, // the requirements can hold at all
}

Question :: struct {
	kind:    Question_Kind,
	c:       ^Check,
	pos:     tokenizer.Pos,
	text:    string,
	key:     string, // of a guess
	shows:   []string, // the names whose values are asked for
	asked:   bool,
	from:    int, // where it stands in the script
	to:      int,
	answer:  Answer,
	example: string,
}

Answer :: enum {
	None, // the solver did not come to it
	Proved,
	Refuted,
	Unknown,
}

// How far the solver goes for one question, in its own steps, so that a slow or busy computer gives the same answers.
// One million is about a third of a second. The clock is only for questions that hang.
STEPS :: 30_000_000
GUESS_STEPS :: 2_000_000
EXACT_STEPS :: 15_000_000
MOST_MILLISECONDS :: 60_000
// Of one procedure. Exact floats get less: what they do not settle in seconds they seldom settle in minutes.
MOST_SECONDS := [Pass]int {
	.Abstract = 120,
	.Exact    = 30,
}

// Stand for the limits until the script is written.
FULL_LIMIT :: "FULL_LIMIT"
GUESS_LIMIT :: "GUESS_LIMIT"

write :: proc(p: ^Prover, format: string, args: ..any) {
	fmt.sbprintf(&p.out, format, ..args)
	strings.write_byte(&p.out, '\n')
}

fresh_name :: proc(p: ^Prover, hint: string) -> string {
	p.count += 1
	return smt_name("", fmt.aprintf("%s!%d", hint, p.count))
}

// A short name for a long term, so that scripts do not explode.
name_term :: proc(p: ^Prover, sort, term: string, hint := "t") -> string {
	if len(term) < 24 || len(p.bound) > 0 {
		return term
	}
	name := fresh_name(p, hint)
	write(p, "(define-fun %s () %s %s)", name, sort, term)
	return name
}

unknown_term :: proc(p: ^Prover, sort, hint: string) -> string {
	if len(p.bound) > 0 {
		// It would have to be another value for each value of the quantifier's variable.
		refuse_proof(p, nil, "the prover cannot use this under a quantifier")
	}
	name := fresh_name(p, hint)
	write(p, "(declare-const %s %s)", name, sort)
	return name
}

// Something that holds on this path. Under a quantifier it holds of every value of its variable.
fact :: proc(p: ^Prover, term: string) {
	if term == "" || term == "true" || p.state.dead {
		return
	}
	whole := term
	if len(p.bound) > 0 {
		b := strings.builder_make()
		strings.write_string(&b, "(forall (")
		for name in p.bound {
			fmt.sbprintf(&b, "(%s Int)", name)
		}
		fmt.sbprintf(&b, ") %s)", term)
		whole = strings.to_string(b)
	}
	if p.state.pc != "true" {
		whole = fmt.aprintf("(=> %s %s)", p.state.pc, whole)
	}
	if whole not_in p.facts {
		p.facts[whole] = true
		write(p, "(assert %s)", whole)
	}
}

ask :: proc(p: ^Prover, q: Question, goal: string) {
	if p.state.dead || p.refused != "" {
		return
	}
	q := q
	q.asked = (q.kind == .Guess) == p.guessing
	if q.asked {
		id := len(p.questions)
		q.from = strings.builder_len(p.out)
		write(p, "(push 1)")
		write(p, "(set-option :rlimit %s)", q.kind == .Guess || q.kind == .Sane ? GUESS_LIMIT : FULL_LIMIT)
		write(p, "(assert %s)", p.state.pc)
		write(p, q.kind == .Sane ? "(assert %s)" : "(assert (not %s))", goal)
		write(p, "(echo \"#%d\")\n(check-sat)", id)
		if q.kind == .Safety || q.kind == .Contract {
			q.shows = write_shows(p)
		}
		write(p, "(echo \"#end\")\n(pop 1)")
		q.to = strings.builder_len(p.out)
		append(&p.questions, q)
	}
	if q.kind != .Sane {
		fact(p, goal)
	}
}

// The program is wrong if `goal` does not hold here.
must :: proc(p: ^Prover, goal: string, node: ^ast.Node, format: string, args: ..any) {
	if p.spec || p.quiet || goal == "true" {
		return // a contract is mathematics: nothing in it can go wrong
	}
	text := fmt.aprintf(format, ..args)
	ask(p, question(p, .Safety, node.pos, text), goal)
}

// A question about the code at `pos`. In a procedure that is run in place of a call, it is reported at the call.
question :: proc(p: ^Prover, kind: Question_Kind, pos: tokenizer.Pos, text: string) -> Question {
	if len(p.inlined) == 0 {
		return {kind = kind, c = p.c, pos = pos, text = text}
	}
	first, last := p.inlined[0], p.inlined[len(p.inlined) - 1]
	return {
		kind = kind, c = first.c, pos = first.pos,
		text = fmt.aprintf("%s (in `%s`, line %d)", text, last.name, pos.line),
	}
}

MOST_SHOWN :: 12

@(private = "file")
write_shows :: proc(p: ^Prover) -> []string {
	labels: [dynamic]string
	#reverse for n in p.names {
		if len(labels) == MOST_SHOWN {
			break
		}
		v := n.val
		if n.entity >= 0 {
			v = p.state.vars[n.entity] or_continue
			if p.all.boxed[n.entity] {
				continue
			}
		}
		if v.type == nil || v.whole {
			continue
		}
		label, term := n.name, v.term
		#partial switch v.type.kind {
		case .Int, .Untyped_Int, .Bool, .Float, .Enum:
		case .Slice:
			label, term = fmt.aprintf("len(%s)", n.name), fmt.aprintf("(s_len %s)", v.term)
		case:
			continue
		}
		seen := false
		for old in labels {
			seen ||= old == label
		}
		if !seen {
			append(&labels, label)
			write(p, "(echo \"#=\")\n(eval %s :completion true)", term)
		}
	}
	return labels[:]
}

// Reads what the solver printed into the questions.
read_answers :: proc(p: ^Prover, said: string) -> (complaint: string) {
	blocks := strings.split(said, "#end")
	for block in blocks {
		at := strings.index_byte(block, '#')
		if at < 0 {
			continue
		}
		if at > 0 && strings.contains(block[:at], "(error") {
			complaint = strings.clone(strings.trim_space(block[:at]))
		}
		parts := strings.split(block[at + 1:], "#=")
		line := strings.index_byte(parts[0], '\n')
		id, ok := strconv.parse_int(line < 0 ? parts[0] : parts[0][:line])
		if !ok || line < 0 || id >= len(p.questions) {
			continue
		}
		q := &p.questions[id]
		status := strings.trim_space(parts[0][line:])
		switch {
		case strings.has_prefix(status, "unsat"):
			q.answer = .Proved
		case strings.has_prefix(status, "sat"):
			q.answer = .Refuted
		case strings.has_prefix(status, "unknown"), strings.has_prefix(status, "timeout"):
			q.answer = .Unknown
		case:
			complaint = strings.clone(status)
		}
		if q.answer == .Refuted {
			q.example = example_of(q.shows, parts[1:])
		}
	}
	return
}

@(private = "file")
example_of :: proc(labels, values: []string) -> string {
	b := strings.builder_make()
	for label, i in labels {
		value := i < len(values) ? value_text(strings.trim_space(values[i])) : ""
		if value == "" {
			continue
		}
		if strings.builder_len(b) > 0 {
			strings.write_string(&b, ", ")
		}
		fmt.sbprintf(&b, "%s = %s", label, value)
	}
	return strings.to_string(b)
}

// "(- 5)" is -5 and "(fp #b0 #x7f #b000...)" is 1. Anything else that is not plain gives "".
value_text :: proc(s: string) -> string {
	switch {
	case strings.has_prefix(s, "(- "):
		return fmt.aprintf("-%s", strings.trim_suffix(s[3:], ")"))
	case strings.has_prefix(s, "(_ +zero"):
		return "0.0"
	case strings.has_prefix(s, "(_ -zero"):
		return "-0.0"
	case strings.has_prefix(s, "(_ NaN"):
		return "NaN"
	case strings.has_prefix(s, "(_ +oo"):
		return "+Inf"
	case strings.has_prefix(s, "(_ -oo"):
		return "-Inf"
	case strings.has_prefix(s, "(fp "):
		return float_text(strings.trim_suffix(s[4:], ")"))
	case strings.has_prefix(s, "("):
		return ""
	}
	return s
}

@(private = "file")
float_text :: proc(s: string) -> string {
	bits: u64
	count: uint
	for part in strings.fields(s) {
		if len(part) < 3 {
			return ""
		}
		each: uint = part[1] == 'x' ? 4 : 1
		value, ok := strconv.parse_u64_of_base(part[2:], each == 4 ? 16 : 2)
		if !ok {
			return ""
		}
		width := each * uint(len(part) - 2)
		bits = bits << width | value
		count += width
	}
	switch count {
	case 16:
		return fmt.aprint(transmute(f16)u16(bits))
	case 32:
		return fmt.aprint(transmute(f32)u32(bits))
	case 64:
		return fmt.aprint(transmute(f64)bits)
	}
	return ""
}

MOST_SOLVERS :: 8

// How floats are written for a script that takes their arithmetic as unknown functions. What can be proved without
// knowing what `x + y` is, as most of what is about indexes, is proved in no time then.
ABSTRACT :: [][2]string {
	{"(_ FloatingPoint 5 11)", "F16"},
	{"(_ FloatingPoint 8 24)", "F32"},
	{"(_ FloatingPoint 11 53)", "F64"},
	{"(_ +zero 5 11)", "F16.zero"},
	{"(_ +zero 8 24)", "F32.zero"},
	{"(_ +zero 11 53)", "F64.zero"},
	{"((_ to_fp 5 11) RNE ", "(F16.from "},
	{"((_ to_fp 8 24) RNE ", "(F32.from "},
	{"((_ to_fp 11 53) RNE ", "(F64.from "},
	{"((_ to_fp 5 11) ", "(F16.of "},
	{"((_ to_fp 8 24) ", "(F32.of "},
	{"((_ to_fp 11 53) ", "(F64.of "},
	{"(fp.roundToIntegral ", "(u.round."},
	{" RNE ", " "},
	{"(fp.", "(u."},
}

@(private = "file")
declare_abstract :: proc(b: ^strings.Builder) {
	for bits in ([]int{16, 32, 64}) {
		fmt.sbprintf(b, "(declare-sort F%d 0)\n", bits)
	}
	for bits in ([]int{16, 32, 64}) {
		fmt.sbprintf(b, "(declare-const F%d.zero F%d)\n(declare-fun F%d.of ((_ BitVec %d)) F%d)\n", bits, bits, bits, bits, bits)
		for from in ([]int{16, 32, 64}) {
			fmt.sbprintf(b, "(declare-fun F%d.from (F%d) F%d)\n", bits, from, bits)
		}
		for name in ([]string{"add", "sub", "mul", "div", "rem"}) {
			fmt.sbprintf(b, "(declare-fun u.%s (F%d F%d) F%d)\n", name, bits, bits, bits)
		}
		for name in ([]string{"neg", "abs", "sqrt", "round.RTN", "round.RTP", "round.RTZ", "round.RNE", "round.RNA"}) {
			fmt.sbprintf(b, "(declare-fun u.%s (F%d) F%d)\n", name, bits, bits)
		}
		for name in ([]string{"lt", "leq", "gt", "geq", "eq"}) {
			fmt.sbprintf(b, "(declare-fun u.%s (F%d F%d) Bool)\n", name, bits, bits)
		}
		for name in ([]string{"isNaN", "isInfinite", "isZero", "isNegative", "isPositive"}) {
			fmt.sbprintf(b, "(declare-fun u.%s (F%d) Bool)\n", name, bits)
		}
	}
}

// The script for one solver. The second time it leaves out what the first has proved.
@(private = "file")
script_text :: proc(all: ^Prove, p: ^Prover, pass: Pass) -> string {
	b := strings.builder_make()
	if pass == .Abstract {
		declare_abstract(&b)
	}
	strings.write_string(&b, strings.to_string(all.types.declared))
	out := strings.to_string(p.out)
	at := 0
	for q in p.questions {
		if pass == .Exact && q.answer == .Proved {
			strings.write_string(&b, out[at:q.from])
			at = q.to
		}
	}
	strings.write_string(&b, out[at:])
	text, _ := strings.replace_all(strings.to_string(b), FULL_LIMIT, pass == .Exact && has_floats(p) ? fmt.tprint(EXACT_STEPS) : fmt.tprint(STEPS))
	text, _ = strings.replace_all(text, GUESS_LIMIT, fmt.tprint(GUESS_STEPS))
	if pass == .Abstract {
		for pair in ABSTRACT {
			text, _ = strings.replace_all(text, pair[0], pair[1])
		}
	}
	return text
}

Pass :: enum {
	Abstract, // floats are not looked into: "it cannot" is right, "it can" may not be
	Exact,
}

has_floats :: proc(p: ^Prover) -> bool {
	return strings.contains(strings.to_string(p.out), "FloatingPoint")
}

// A procedure on its way through the solver.
Job :: struct {
	info:     ^PProc,
	at:       int, // in the list of all procedures
	p:        ^Prover,
	pass:     Pass,
	guessing: bool,
	round:    int, // of guessing
	dropped:  map[string]bool, // guesses that do not hold
}

// Several at a time; the next one starts as soon as one is done.
solve_jobs :: proc(all: ^Prove, jobs: ^[dynamic]Job, provers: []^Prover) {
	Run :: struct {
		process: os.Process,
		job:     Job,
		busy:    bool,
		key:     string,
		since:   time.Tick,
	}
	runs: [MOST_SOLVERS]Run
	next, busy := 0, 0
	for next < len(jobs) || busy > 0 {
		for &run, i in runs {
			if !run.busy {
				if next == len(jobs) {
					continue
				}
				job := jobs[next]
				next += 1
				script := script_text(all, job.p, job.pass)
				key := answer_key(all, script, job.pass)
				if said, known := known_answer(all, key); known {
					take_answers(job.p, said)
					finish_job(all, jobs, provers, job)
					continue
				}
				run = {start_solver(all, script, i, job.pass), job, true, key, time.tick_now()}
				busy += 1
				continue
			}
			_, err := os.process_wait(run.process, time.Millisecond)
			if err == os.General_Error.Timeout {
				continue
			}
			if err != nil {
				fail("cannot wait for the solver", err)
			}
			run.busy = false
			busy -= 1
			said, read_err := os.read_entire_file(answer_path(all, i), context.allocator)
			if read_err != nil {
				fail("cannot read what the solver said", read_err)
			}
			take_answers(run.job.p, string(said))
			if run.job.p.complaint == "" && time.tick_since(run.since) < SURE_WITHIN {
				keep_answer(all, i, run.key, string(said))
			}
			finish_job(all, jobs, provers, run.job)
		}
	}
}

@(private = "file")
finish_job :: proc(all: ^Prove, jobs: ^[dynamic]Job, provers: []^Prover, done: Job) {
	job := done
	provers[job.at] = job.p
	if after_answers(all, &job) {
		append(jobs, job)
	} else {
		provers[job.at] = job.p
	}
}

@(private = "file")
take_answers :: proc(p: ^Prover, said: string) {
	if complaint := read_answers(p, said); complaint != "" && p.complaint == "" {
		p.complaint = complaint
	}
}

@(private = "file")
answer_path :: proc(all: ^Prove, i: int) -> string {
	return fmt.aprintf("%s/%d.out", all.folder, i)
}

@(private = "file")
start_solver :: proc(all: ^Prove, text: string, i: int, pass: Pass) -> os.Process {
	script := fmt.aprintf("%s/%d.smt2", all.folder, i)
	if err := os.write_entire_file(script, transmute([]u8)text); err != nil {
		fail("cannot write", script, err)
	}
	out, err := os.open(answer_path(all, i), {.Write, .Create, .Trunc})
	if err != nil {
		fail("cannot write", answer_path(all, i), err)
	}
	defer os.close(out)
	process, start_err := os.process_start({command = {all.solver, "-memory:2048", fmt.aprintf("-T:%d", MOST_SECONDS[pass]), fmt.aprintf("-t:%d", MOST_MILLISECONDS), script}, stdout = out, stderr = out})
	if start_err != nil {
		fail("cannot start the solver", all.solver, start_err, "(install z3, or set Z3 to its path)")
	}
	return process
}
