package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:strings"

/*
What the prover knows at one place in a procedure: what each variable holds and what each heap looks like, as terms of
the solver, and the path condition, which is true exactly when a run gets here.

Paths that meet are joined with "if the path was this one, then that value", so nothing is lost there. Only loops and
calls forget, and then what the author wrote about them, or what the prover could guess, takes its place.
*/

Val :: struct {
	term:  string,
	type:  ^PType,
	whole: bool, // an integer known while compiling
	value: i128, // when `whole`
	real:  Maybe(f64), // a float known while compiling, that has no type yet
	zeros: uint, // so many low bits are 0
	bits:  Bit_Note,
}

// What is known of an integer that was made to set, clear or read one bit.
Bit_Note :: struct {
	kind:   enum {
		None,
		One, // `1 << number`
		Others, // `~(1 << number)`
		Shifted, // `of >> number`
		Test, // zero unless `of` holds
	},
	number: string,
	of:     string, // of `Others` the bit itself
}

PState :: struct {
	pc:    string,
	dead:  bool, // no run gets here
	vars:  map[i32]Val, // entity to value. Of a boxed one the term is its object. Globals are missing until written
	heaps: map[string]string, // element type to heap, missing until written
	epoch: ^Epoch, // what the missing ones hold
	next:  string, // no object made so far has this number or a higher one
}

PName :: struct {
	name:   string,
	entity: i32, // -1 when `val` says it all
	val:    Val,
}

Inlined :: struct {
	name: string,
	c:    ^Check, // where it is called
	pos:  tokenizer.Pos,
	info: ^PProc,
}

PLoop :: struct {
	label:     string,
	is_switch: bool,
	is_block:  bool, // with a label, which only a `break` that names it leaves
	defers:    int,
	breaks:    [dynamic]PState,
	continues: [dynamic]PState,
}

// One procedure that is being run, or one that is run in its place.
PFrame :: struct {
	info:    ^PProc,
	results: []i32, // where the results are kept, entities or made-up numbers
	returned: []i32, // what the results were when the procedure returned
	types:   []^PType,
	returns: [dynamic]PState,
	loops:   [dynamic]PLoop,
	defers:  [dynamic]^ast.Stmt,
}

Prover :: struct {
	all:       ^Prove,
	types:     ^PTypes,
	info:      ^PProc,
	c:         ^Check,
	out:       strings.Builder,
	count:     int,
	facts:     map[string]bool,
	questions: [dynamic]Question,
	state:     PState,
	old:       PState, // at the start of the procedure, or before the call whose contract is read
	names:     [dynamic]PName,
	places:    map[i32]PPlace, // of the variables that stand for a part of something else
	frame:     ^PFrame,
	inlined:   [dynamic]Inlined,
	declared:  map[string]bool, // first values of globals and heaps
	epochs:    int, // how many there are
	addresses: [dynamic]string, // of globals
	globals:   map[i32]int, // their numbers in the script, in the order in which they are met
	first_next: string, // `next` at the start: every older object is below it
	bound:     [dynamic]string, // variables of the quantifiers around this
	uses:      ^[dynamic]Bound_Use, // where the elements that a quantifier speaks of are noted
	spec:      bool, // reading a contract
	spec_pos:  tokenizer.Pos,
	quiet:     bool, // working out a guess: nothing is asked
	guessing:  bool,
	falls:     PState, // what `fallthrough` takes into the next clause
	dropped:   map[string]bool, // guesses that did not hold
	refused:   string,
	refused_c: ^Check,
	refused_pos: tokenizer.Pos,
	complaint: string, // from the solver, which means a bug in here
	trusts:    map[string]bool, // calls whose code is not here
}

// Gives up on the procedure. What is evaluated after this no longer matters.
refuse_proof :: proc(p: ^Prover, node: ^ast.Node, format: string, args: ..any) -> Val {
	if p.refused == "" {
		p.refused = fmt.aprintf(format, ..args)
		p.refused_c = p.c
		p.refused_pos = p.spec || node == nil ? p.spec_pos : node.pos
		if len(p.inlined) > 0 {
			p.refused = fmt.aprintf("%s (in `%s`, line %d)", p.refused, p.inlined[len(p.inlined) - 1].name, p.refused_pos.line)
			p.refused_c, p.refused_pos = p.inlined[0].c, p.inlined[0].pos
		}
	}
	return {term = "0", type = ptype_of(p.types, "int")}
}

copy_pstate :: proc(s: PState) -> PState {
	n := s
	n.vars, n.heaps = nil, nil
	for k, v in s.vars {
		n.vars[k] = v
	}
	for k, v in s.heaps {
		n.heaps[k] = v
	}
	return n
}

// Goes on only where the condition holds.
narrow :: proc(p: ^Prover, cond: string) {
	switch {
	case cond == "true" || p.state.dead:
	case cond == "false":
		p.state.dead = true
	case p.state.pc == "true":
		p.state.pc = name_term(p, "Bool", cond, "path")
	case:
		p.state.pc = name_term(p, "Bool", fmt.aprintf("(and %s %s)", p.state.pc, cond), "path")
	}
}

negated :: proc(term: string) -> string {
	switch term {
	case "true":
		return "false"
	case "false":
		return "true"
	}
	return fmt.aprintf("(not %s)", term)
}

heap_sort :: proc(elem: ^PType) -> string {
	return fmt.aprintf("(Array Int (Array Int %s))", elem.sort)
}

first_heap :: proc(p: ^Prover, epoch: ^Epoch, elem: ^PType) -> string {
	return first_term(p, epoch, fmt.aprintf("heap of %s", elem.name), heap_sort(elem))
}

heap_of :: proc(p: ^Prover, elem: ^PType) -> string {
	return p.state.heaps[elem.name] or_else first_heap(p, p.state.epoch, elem)
}

set_heap :: proc(p: ^Prover, elem: ^PType, term: string) {
	p.state.heaps[elem.name] = name_term(p, heap_sort(elem), term, "heap")
}

// A name that no other global has, and that stays the same when something else in the program changes, so that answers
// of the solver can be used again.
@(private = "file")
global_label :: proc(p: ^Prover, index: i32) -> string {
	if index not_in p.globals {
		p.globals[index] = len(p.globals) + 1
	}
	return fmt.aprintf("%s %d", entity(p.c, index).name, p.globals[index])
}

first_global :: proc(p: ^Prover, epoch: ^Epoch, index: i32) -> Val {
	type := ptype_of(p.types, entity_type(p.c, index))
	return {term = first_term(p, epoch, fmt.aprintf("global %s", global_label(p, index)), type.sort), type = type}
}

/*
The object of a global whose address is taken. It is older than anything that the procedure makes, so a pointer that
came from outside may point to it.
*/
global_object :: proc(p: ^Prover, index: i32) -> string {
	name := smt_name("address of ", global_label(p, index))
	if name not_in p.declared {
		p.declared[name] = true
		write(p, "(declare-const %s Int)", name)
		write(p, "(assert (and (< 0 %s) (< %s %s)))", name, name, p.first_next)
		for other in p.addresses {
			write(p, "(assert (not (= %s %s)))", name, other)
		}
		append(&p.addresses, name)
	}
	return name
}

new_object :: proc(p: ^Prover) -> string {
	object := p.state.next
	p.state.next = name_term(p, "Int", fmt.aprintf("(+ %s 1)", object), "next")
	return object
}

// Any value of the type.
unknown_val :: proc(p: ^Prover, type: ^PType, hint: string) -> Val {
	return settled(p, {term = unknown_term(p, type.sort, hint), type = type})
}

// Tells the solver what every value of the type fulfils.
settled :: proc(p: ^Prover, v: Val) -> Val {
	if !v.whole && v.type != nil {
		fact(p, in_type(v.type, v.term, p.state.next))
	}
	return v
}

// Joins the paths that meet here. They exclude each other.
join_pstates :: proc(p: ^Prover, states: []PState) -> PState {
	live: [dynamic]PState
	for s in states {
		if !s.dead {
			append(&live, s)
		}
	}
	switch len(live) {
	case 0:
		return {dead = true, pc = "false", next = "1"}
	case 1:
		return live[0]
	}
	joined := live[len(live) - 1]
	for i := len(live) - 2; i >= 0; i -= 1 {
		joined = join_two(p, live[i], joined)
	}
	return joined
}

@(private = "file")
join_two :: proc(p: ^Prover, a, b: PState) -> (n: PState) {
	pick :: proc(p: ^Prover, cond, sort, a, b: string) -> string {
		return a == b ? a : name_term(p, sort, fmt.aprintf("(ite %s %s %s)", cond, a, b), "join")
	}
	n.pc = name_term(p, "Bool", fmt.aprintf("(or %s %s)", a.pc, b.pc), "path")
	n.epoch = join_epochs(p, a, b)
	n.next = pick(p, a.pc, "Int", a.next, b.next)
	for k in sorted_keys(a.vars) {
		v := a.vars[k]
		w, both := b.vars[k]
		if !both {
			if !is_global(p, k) {
				continue
			}
			w = first_global(p, b.epoch, k)
		}
		if v.term == w.term {
			n.vars[k] = v
			continue
		}
		sort := p.all.boxed[k] ? "Int" : v.type.sort
		n.vars[k] = {term = pick(p, a.pc, sort, v.term, w.term), type = v.type, zeros = min(v.zeros, w.zeros)}
	}
	for k in sorted_keys(b.vars) {
		w := b.vars[k]
		if k not_in a.vars && is_global(p, k) {
			v := first_global(p, a.epoch, k)
			n.vars[k] = {term = pick(p, a.pc, w.type.sort, v.term, w.term), type = w.type}
		}
	}
	for k in sorted_keys(a.heaps) {
		join_heap(p, &n, k, a, b)
	}
	for k in sorted_keys(b.heaps) {
		if k not_in a.heaps {
			join_heap(p, &n, k, a, b)
		}
	}
	return
}

@(private = "file")
join_heap :: proc(p: ^Prover, n: ^PState, key: string, a, b: PState) {
	elem := ptype_of(p.types, key)
	v := a.heaps[key] or_else first_heap(p, a.epoch, elem)
	w := b.heaps[key] or_else first_heap(p, b.epoch, elem)
	n.heaps[key] = v == w ? v : name_term(p, heap_sort(elem), fmt.aprintf("(ite %s %s %s)", a.pc, v, w), "heap")
}

is_global :: proc(p: ^Prover, index: i32) -> bool {
	e := entity(p.c, index) or_else nil
	return e != nil && e.kind == .Variable && e.pkg != ""
}

/*
Where a value is kept: in a variable, in a heap, or nowhere, when it was just worked out. The path leads from there to
the part that is meant.
*/
PPlace_Kind :: enum {
	Value,
	Var,
	Heap, // one element
	Row, // an array that has an object of its own
}

PStep :: struct {
	from:  ^PType, // a struct, or an array
	field: int, // of a struct
	index: string, // of an array
	picks: []int, // of an array, for `v.xz`: these elements of it, as an array
	made:  ^PType, // the type of that one
}

PPlace :: struct {
	kind:   PPlace_Kind,
	base:   Val, // Value
	entity: i32, // Var
	object: string, // Heap, Row
	index:  string, // Heap
	from:   ^PType, // the type before the path
	type:   ^PType, // the type after it
	path:   []PStep,
}

with_step :: proc(place: PPlace, step: PStep, type: ^PType) -> PPlace {
	path: [dynamic]PStep
	append(&path, ..place.path)
	append(&path, step)
	n := place
	n.path, n.type = path[:], type
	return n
}

@(private = "file")
read_base :: proc(p: ^Prover, place: PPlace) -> Val {
	switch place.kind {
	case .Value:
		return place.base
	case .Var:
		if v, ok := p.state.vars[place.entity]; ok {
			return v
		}
		return is_global(p, place.entity) ? first_global(p, p.state.epoch, place.entity) : {}
	case .Heap:
		heap := heap_of(p, place.from)
		return {term = fmt.aprintf("(select (select %s %s) %s)", heap, place.object, place.index), type = place.from}
	case .Row:
		return {term = fmt.aprintf("(select %s %s)", heap_of(p, place.from.elem), place.object), type = place.from}
	}
	return {}
}

read_place :: proc(p: ^Prover, place: PPlace, node: ^ast.Node) -> Val {
	v := read_base(p, place)
	if v.type == nil {
		return refuse_proof(p, node, "a variable is used that the prover has lost sight of")
	}
	if len(place.path) == 0 {
		return settled(p, v)
	}
	term := v.term
	for step in place.path {
		if len(step.picks) > 0 {
			term = name_term(p, step.from.sort, term, "array")
		}
		term = part_of(step, term)
	}
	return settled(p, {term = name_term(p, place.type.sort, term), type = place.type})
}

@(private = "file")
part_of :: proc(step: PStep, term: string) -> string {
	if step.from.kind == .Struct {
		return fmt.aprintf("(%s %s)", field_name(step.from, step.from.fields[step.field].name), term)
	}
	if len(step.picks) > 0 {
		picked, _ := zero_of(step.made)
		for at, i in step.picks {
			picked = fmt.aprintf("(store %s %d (select %s %d))", picked, i, term, at)
		}
		return picked
	}
	return fmt.aprintf("(select %s %s)", term, step.index)
}

// The value `whole` with the part at the end of the path replaced.
@(private = "file")
replaced :: proc(p: ^Prover, whole: string, path: []PStep, part: string) -> string {
	if len(path) == 0 {
		return part
	}
	step := path[0]
	base := name_term(p, step.from.sort, whole)
	inner := replaced(p, part_of(step, base), path[1:], part)
	if len(step.picks) > 0 {
		// In this order, as `v.xx = {1, 2}` leaves the 2.
		inner = name_term(p, step.made.sort, inner, "array")
		all := base
		for at, i in step.picks {
			all = fmt.aprintf("(store %s %d (select %s %d))", all, at, inner, i)
		}
		return all
	}
	if step.from.kind == .Array || step.from.kind == .Matrix {
		return fmt.aprintf("(store %s %s %s)", base, step.index, inner)
	}
	return with_field(step.from, base, step.field, inner)
}

with_field :: proc(type: ^PType, base: string, field: int, value: string) -> string {
	b := strings.builder_make()
	fmt.sbprintf(&b, "(%s", make_name(type))
	for f, i in type.fields {
		if i == field {
			fmt.sbprintf(&b, " %s", value)
		} else {
			fmt.sbprintf(&b, " (%s %s)", field_name(type, f.name), base)
		}
	}
	strings.write_string(&b, ")")
	return strings.to_string(b)
}

write_place :: proc(p: ^Prover, place: PPlace, v: Val, node: ^ast.Node) {
	if p.state.dead {
		return
	}
	term := v.term
	if len(place.path) > 0 {
		base := read_base(p, place)
		if base.type == nil {
			refuse_proof(p, node, "a variable is written that the prover has lost sight of")
			return
		}
		term = replaced(p, base.term, place.path, v.term)
	}
	switch place.kind {
	case .Value:
		refuse_proof(p, node, "this writes to something that is not a variable")
	case .Var:
		n := Val{term = name_term(p, place.from.sort, term, "v"), type = place.from}
		if len(place.path) == 0 {
			n.whole, n.value, n.zeros = v.whole, v.value, v.zeros
		}
		p.state.vars[place.entity] = n
	case .Heap:
		heap := heap_of(p, place.from)
		row := fmt.aprintf("(store (select %s %s) %s %s)", heap, place.object, place.index, term)
		set_heap(p, place.from, fmt.aprintf("(store %s %s %s)", heap, place.object, row))
	case .Row:
		set_heap(p, place.from.elem, fmt.aprintf("(store %s %s %s)", heap_of(p, place.from.elem), place.object, term))
	}
}
