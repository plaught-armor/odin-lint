package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:strings"

/*
Loops. The solver cannot run one, so it needs something that holds at the start of every turn: an invariant. It is
asked when the loop is reached and again after a turn from any state in which it held. In between, all that the loop
changes is forgotten.

The author writes the interesting ones, as `// invariant: EXPRESSION` above the loop or at the top of its body. The
dull ones are guessed: that a counter does not go down, stays below its limit, moves together with another one. The
guesses that do not hold are thrown out until the rest hold together.
*/

PLoop_Kind :: enum {
	While,
	Range,
	Elements, // of an array or a dynamic array: both are read anew at every turn
	Slice,
	Text,
}

Turning :: struct {
	kind:       PLoop_Kind,
	node:       ^ast.Node,
	label:      ^ast.Expr,
	cond:       ^ast.Expr,
	post:       ^ast.Stmt,
	body:       ^ast.Stmt,
	vals:       []^ast.Expr,
	backwards:  bool,
	turn:       i32, // the made-up variable that counts the turns
	low, high:  Val, // Range, taken once
	high_expr:  ^ast.Expr, // read again at every turn
	closed:     bool, // `..=`
	over:       PPlace, // Elements, Slice, Text
	first:      string, // Elements of a part of an array: where that starts
	length:     string, // and how long it is
	members:    string, // Range over a bit set: the set, taken once
	invariants: []Clause,
	measures:   []Measure,
}

Measure_Kind :: enum {
	Number,
	Length,
	Object,
	End, // of a slice, in its object
}

// Something that the loop changes and guesses are made about.
Measure :: struct {
	kind:   Measure_Kind,
	name:   string,
	entity: i32,
	expr:   ^ast.Expr, // for a field
	start:  string, // its value before the loop
}

Guess :: struct {
	key:  string,
	term: string,
}

run_loop :: proc(p: ^Prover, stmt: ^ast.Stmt) {
	names := len(p.names)
	loop, nodes := loop_of(p, stmt)
	if p.refused != "" || p.state.dead {
		return
	}
	effects := effects_in(p.all, p.c, nodes)
	effects.writes[{root = {loop.turn, ""}}] = true
	loop.invariants = loop_clauses(p, stmt, loop.body)
	loop.measures = measures_of(p, &effects, &loop)
	check_loop(p, &loop, "when the loop starts")
	havoc(p, &effects, stmt)
	turn := p.state.vars[loop.turn].term
	fact(p, fmt.aprintf("(<= 0 %s)", turn))
	assume_loop(p, &loop)
	again := loop_condition(p, &loop)
	if p.refused != "" {
		return
	}
	over := copy_pstate(p.state)
	narrow(p, again)
	append(&p.frame.loops, PLoop{label = loop.label == nil ? "" : text_of(p.c, loop.label), defers = len(p.frame.defers)})
	if loop.members != "" {
		pass_over(p, &loop)
	}
	bind_values(p, &loop)
	run_stmt(p, loop.body)
	left := pop(&p.frame.loops)
	append(&left.continues, p.state)
	if p.refused != "" {
		return
	}
	p.state = join_pstates(p, left.continues[:])
	if !p.state.dead {
		run_stmt(p, loop.post)
		next_turn(p, &loop)
		check_loop(p, &loop, "after a turn of the loop")
	}
	p.state = over
	narrow(p, negated(again))
	append(&left.breaks, p.state)
	p.state = join_pstates(p, left.breaks[:])
	resize(&p.names, names)
}

// A number that is not in the set has no turn: it goes on to the next one.
@(private = "file")
pass_over :: proc(p: ^Prover, loop: ^Turning) {
	at := position(p, loop)
	member := name_term(p, "Bool", fmt.aprintf("(select %s %s)", loop.members, at), "member")
	without := copy_pstate(p.state)
	narrow(p, member)
	fact(p, in_type(loop.low.type, at, p.state.next))
	taken := p.state
	p.state = without
	narrow(p, negated(member))
	append(&p.frame.loops[len(p.frame.loops) - 1].continues, p.state)
	p.state = taken
}

@(private = "file")
loop_of :: proc(p: ^Prover, stmt: ^ast.Stmt) -> (loop: Turning, nodes: []^ast.Node) {
	list: [dynamic]^ast.Node
	loop.node = stmt
	loop.turn = made_up(p)
	p.state.vars[loop.turn] = {term = "0", type = ptype_of(p.types, "untyped integer")}
	#partial switch n in stmt.derived {
	case ^ast.For_Stmt:
		run_stmt(p, n.init)
		loop.label, loop.cond, loop.post, loop.body = n.label, n.cond, n.post, n.body
		for node in ([]^ast.Node{n.cond, n.post, n.body}) {
			if node != nil {
				append(&list, node)
			}
		}
	case ^ast.Range_Stmt:
		run_stmt(p, n.init)
		loop.label, loop.body, loop.vals, loop.backwards = n.label, n.body, n.vals, n.reverse
		range_of(p, &loop, n)
		append(&list, stmt)
	}
	return loop, list[:]
}

@(private = "file")
range_of :: proc(p: ^Prover, loop: ^Turning, n: ^ast.Range_Stmt) {
	over := ast.unparen_expr(n.expr)
	if range, ok := over.derived.(^ast.Binary_Expr); ok {
		#partial switch range.op.kind {
		case .Range_Half, .Range_Full, .Ellipsis:
			loop.kind = .Range
			type := value_type(p, loop)
			loop.low = convert(p, val_of(p, range.left, type), type, range.left)
			loop.high = convert(p, val_of(p, range.right, type), type, range.right)
			loop.high_expr = range.right
			loop.closed = range.op.kind != .Range_Half
			if p.refused == "" && !is_whole_type(type) {
				refuse_proof(p, n, "the prover knows only loops over integers")
			}
			return
		}
	}
	_, literal := over.derived.(^ast.Comp_Lit) // begins with the name of a type as well
	if type, ok := entity(p.c, entity_at(p.c, over.pos.offset)); ok && type.kind == .Type && !literal {
		members_range(p, loop, n, type_from(p, over))
		return
	}
	if place, low, high, ok := cut_place(p, over); ok {
		loop.kind, loop.over, loop.first = .Elements, place, low
		loop.length = name_term(p, "Int", fmt.aprintf("(- %s %s)", high, low), "length")
		return
	}
	loop.over = pplace_of(p, over)
	if p.refused != "" {
		return
	}
	if loop.over.type.kind == .Pointer {
		loop.over = pointed(p, read_place(p, loop.over, over), over)
	}
	type := loop.over.type
	switch {
	case type.kind == .Array, type.kind == .Slice && type.dynamic_array:
		loop.kind = .Elements
	case type.kind == .Slice:
		loop.kind = type.string_like && type.name != "cstring" ? .Text : .Slice
		v := read_place(p, loop.over, over)
		v.term = name_term(p, "Slice", v.term, "over")
		loop.over = {kind = .Value, base = v, from = type, type = type}
	case type.kind == .Bit_Set:
		set_range(p, loop, read_place(p, loop.over, over))
	case:
		refuse_proof(p, n, "the prover does not know loops over `%s`", type.name)
	}
}

// `for kind in Kind`
@(private = "file")
members_range :: proc(p: ^Prover, loop: ^Turning, n: ^ast.Range_Stmt, type: ^PType) {
	count := members_in_a_row(type)
	if count == 0 {
		refuse_proof(p, n, "the prover does not know loops over `%s`", type.name)
		return
	}
	loop.kind = .Range
	loop.low, loop.high = int_val(0, type), int_val(i128(count - 1), type)
	loop.closed = true
}

@(private = "file")
loop_ident :: proc(loop: ^Turning, i: int) -> (ident: ^ast.Ident, by_address: bool) {
	if i >= len(loop.vals) || loop.vals[i] == nil {
		return
	}
	name := loop.vals[i]
	if unary, ok := name.derived.(^ast.Unary_Expr); ok {
		name, by_address = unary.expr, true
	}
	ident, _ = name.derived.(^ast.Ident)
	if ident != nil && ident.name == "_" {
		ident = nil
	}
	return
}

@(private = "file")
value_type :: proc(p: ^Prover, loop: ^Turning) -> ^PType {
	if ident, _ := loop_ident(loop, 0); ident != nil {
		return ptype_of(p.types, entity_type(p.c, entity_at(p.c, ident.pos.offset)))
	}
	return ptype_of(p.types, "int")
}

// The number of the range, or the index of the element, whose turn it is.
@(private = "file")
position :: proc(p: ^Prover, loop: ^Turning) -> string {
	turn := p.state.vars[loop.turn].term
	#partial switch loop.kind {
	case .Range:
		if loop.backwards {
			return fmt.aprintf(loop.closed ? "(- %s %s)" : "(- %s 1 %s)", loop.high.term, turn)
		}
		return loop.low.term == "0" ? turn : fmt.aprintf("(+ %s %s)", loop.low.term, turn)
	case .Elements, .Slice:
		if loop.backwards {
			return fmt.aprintf("(- %s 1 %s)", over_length(p, loop), turn)
		}
	}
	return turn
}

@(private = "file")
over_length :: proc(p: ^Prover, loop: ^Turning) -> string {
	if loop.length != "" {
		return loop.length
	}
	if loop.over.type.kind == .Array {
		return fmt.aprint(loop.over.type.count)
	}
	return fmt.aprintf("(s_len %s)", read_place(p, loop.over, loop.node).term)
}

// The condition for another turn.
@(private = "file")
loop_condition :: proc(p: ^Prover, loop: ^Turning) -> string {
	term := "true"
	switch loop.kind {
	case .While:
		if loop.cond != nil {
			term = val_of(p, loop.cond).term
		}
	case .Range:
		high := loop.high
		if loop.high_expr != nil {
			high = convert(p, val_of(p, loop.high_expr, high.type), high.type, loop.high_expr)
		}
		if loop.backwards {
			if high.term != loop.high.term {
				refuse_proof(p, loop.node, "the end of this backwards loop may change while it runs")
			}
			term = fmt.aprintf("(<= %s %s)", loop.low.term, position(p, loop))
		} else {
			term = fmt.aprintf("(%s %s %s)", loop.closed ? "<=" : "<", position(p, loop), high.term)
		}
	case .Elements, .Slice, .Text:
		if loop.backwards && (loop.kind == .Text || loop.over.type.dynamic_array) {
			refuse_proof(p, loop.node, "the prover does not know this loop backwards")
		}
		term = fmt.aprintf("(< %s %s)", p.state.vars[loop.turn].term, over_length(p, loop))
	}
	return name_term(p, "Bool", term, "again")
}

// Gives the variables of the loop their values for this turn.
@(private = "file")
bind_values :: proc(p: ^Prover, loop: ^Turning) {
	first, by_address := loop_ident(loop, 0)
	second, _ := loop_ident(loop, 1)
	at := name_term(p, "Int", position(p, loop), "at")
	if second != nil {
		type := ptype_of(p.types, entity_type(p.c, entity_at(p.c, second.pos.offset)))
		declare_var(p, second, {term = loop.kind == .Range ? p.state.vars[loop.turn].term : at, type = type})
	}
	if first == nil {
		return
	}
	type := value_type(p, loop)
	#partial switch loop.kind {
	case .Range:
		declare_var(p, first, {term = at, type = type})
	case .Text:
		declare_var(p, first, unknown_val(p, type, first.name))
	case .Elements, .Slice:
		place := element_at(p, loop, at)
		if by_address {
			index := entity_at(p.c, first.pos.offset)
			p.places[index] = place
			append(&p.names, PName{name = first.name, entity = index})
		} else {
			declare_var(p, first, read_place(p, place, loop.node))
		}
	}
}

@(private = "file")
element_at :: proc(p: ^Prover, loop: ^Turning, at: string) -> PPlace {
	over := loop.over
	elem := over.type.elem
	if over.type.kind == .Array {
		if over.kind == .Row && len(over.path) == 0 {
			return {kind = .Heap, object = over.object, index = at, from = elem, type = elem}
		}
		index := loop.first == "" || loop.first == "0" ? at : fmt.aprintf("(+ %s %s)", loop.first, at)
		return with_step(over, {from = over.type, index = index}, elem)
	}
	s := name_term(p, "Slice", read_place(p, over, loop.node).term, "slice")
	index := over.type.dynamic_array ? at : fmt.aprintf("(+ (s_off %s) %s)", s, at)
	return {kind = .Heap, object = fmt.aprintf("(s_obj %s)", s), index = index, from = elem, type = elem}
}

@(private = "file")
next_turn :: proc(p: ^Prover, loop: ^Turning) {
	if p.state.dead || p.refused != "" {
		return
	}
	turn := p.state.vars[loop.turn]
	term := fmt.aprintf("(+ %s 1)", turn.term)
	if loop.kind == .Text {
		// A rune takes one to four bytes.
		term = unknown_term(p, "Int", "turn")
		fact(p, fmt.aprintf("(and (< %s %s) (<= %s (+ %s 4)) (<= %s %s))", turn.term, term, term, turn.term, term, over_length(p, loop)))
	}
	p.state.vars[loop.turn] = {term = name_term(p, "Int", term, "turn"), type = turn.type}
}

// In an invariant the variable of a range is the number whose turn is next. After the last turn that is the end. Odin
// does not allow a variable that is used in a comment only, so `index` is the number of turns that are over, unless
// something else has that name. In a text it is the number of bytes.
@(private = "file")
name_position :: proc(p: ^Prover, loop: ^Turning) {
	taken := false
	for name in p.names {
		taken ||= name.name == "index"
	}
	if !taken && loop.members == "" {
		append(&p.names, PName{name = "index", entity = -1, val = math_int(p, p.state.vars[loop.turn].term)})
	}
	ident, _ := loop_ident(loop, loop.kind == .Range ? 0 : 1)
	if loop.kind != .While && ident != nil {
		append(&p.names, PName{name = ident.name, entity = -1, val = math_int(p, position(p, loop))})
	}
}

@(private = "file")
check_loop :: proc(p: ^Prover, loop: ^Turning, time: string) {
	names := len(p.names)
	name_position(p, loop)
	for clause in loop.invariants {
		goal := clause_term(p, clause)
		ask(p, question(p, .Contract, clause.pos, fmt.aprintf("`invariant: %s` may not hold %s", clause.text, time)), goal)
	}
	resize(&p.names, names)
	for guess in guesses_of(p, loop) {
		if !p.dropped[guess.key] {
			ask(p, {kind = .Guess, key = guess.key}, guess.term)
		}
	}
}

@(private = "file")
assume_loop :: proc(p: ^Prover, loop: ^Turning) {
	names := len(p.names)
	name_position(p, loop)
	for clause in loop.invariants {
		fact(p, clause_term(p, clause))
	}
	resize(&p.names, names)
	for guess in guesses_of(p, loop) {
		if !p.dropped[guess.key] {
			fact(p, guess.term)
		}
	}
}

MOST_MEASURES :: 6

@(private = "file")
measures_of :: proc(p: ^Prover, effects: ^Effects, loop: ^Turning) -> []Measure {
	measures: [dynamic]Measure
	append(&measures, Measure{kind = .Number, name = "turn", entity = loop.turn})
	changed: map[i32]bool
	for w in effects.writes {
		if w.heap == "" && w.root.base >= 0 && w.root.base in p.state.vars && !p.all.boxed[w.root.base] {
			changed[w.root.base] = true
		}
	}
	for index in sorted_keys(changed) {
		type := p.state.vars[index].type
		name := entity(p.c, index).name
		if len(measures) < MOST_MEASURES && is_whole_type(type) {
			append(&measures, Measure{kind = .Number, name = name, entity = index})
		}
		if type.kind == .Slice {
			append(&measures, Measure{kind = .Length, name = name, entity = index})
			if !type.dynamic_array {
				append(&measures, Measure{kind = .Object, name = name, entity = index})
				append(&measures, Measure{kind = .End, name = name, entity = index})
			}
		}
	}
	field_measures(p, loop, &measures)
	for &m in measures {
		m.start = measure_term(p, m)
	}
	return measures[:]
}

// Fields that are counted: `self.count += 1`.
@(private = "file")
field_measures :: proc(p: ^Prover, loop: ^Turning, measures: ^[dynamic]Measure) {
	for e in parts_of(loop.body, proc(n: ^ast.Node) -> ^ast.Expr {
		assign, ok := n.derived.(^ast.Assign_Stmt)
		if !ok || len(assign.lhs) != 1 {
			return nil
		}
		_, is_field := assign.lhs[0].derived.(^ast.Selector_Expr)
		return is_field ? assign.lhs[0] : nil
	}) {
		if len(measures) >= MOST_MEASURES || !is_known_here(p, e) || !is_whole_type(ptype_of(p.types, type_of(p.c, e))) {
			continue
		}
		name := text_of(p.c, e)
		seen := false
		for m in measures {
			seen ||= m.name == name
		}
		if !seen {
			append(measures, Measure{kind = .Number, name = name, entity = -1, expr = e})
		}
	}
}

@(private = "file")
measure_term :: proc(p: ^Prover, m: Measure) -> string {
	if m.expr != nil {
		return quiet_val(p, m.expr).term
	}
	term := p.state.vars[m.entity].term
	switch m.kind {
	case .Number:
	case .Length:
		return fmt.aprintf("(s_len %s)", term)
	case .Object:
		return fmt.aprintf("(s_obj %s)", term)
	case .End:
		return fmt.aprintf("(+ (s_off %s) (s_len %s))", term, term)
	}
	return term
}

// Works something out without asking whether it can go wrong, and without a trace.
@(private = "file")
quiet_val :: proc(p: ^Prover, e: ^ast.Expr) -> Val {
	was := p.quiet
	p.quiet = true
	v := val_of(p, e)
	p.quiet = was
	return v
}

// The expressions that `pick` finds in the code, one for each text.
@(private = "file")
parts_of :: proc(root: ^ast.Node, pick: proc(n: ^ast.Node) -> ^ast.Expr) -> []^ast.Expr {
	Finder :: struct {
		found: [dynamic]^ast.Expr,
		pick:  proc(n: ^ast.Node) -> ^ast.Expr,
	}
	f := Finder{pick = pick}
	visit := ast.Visitor {
		visit = proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
			f := (^Finder)(v.data)
			if node == nil {
				return nil
			}
			if e := f.pick(node); e != nil {
				append(&f.found, e)
			}
			return v
		},
		data = &f,
	}
	if root != nil {
		ast.walk(&visit, root)
	}
	return f.found[:]
}

// True if the expression is made only of variables and fields that exist before the loop.
@(private = "file")
is_known_here :: proc(p: ^Prover, e: ^ast.Expr) -> bool {
	#partial switch n in e.derived {
	case ^ast.Basic_Lit:
		return n.tok.kind == .Integer
	case ^ast.Paren_Expr:
		return is_known_here(p, n.expr)
	case ^ast.Ident:
		index := entity_at(p.c, n.pos.offset)
		found := entity(p.c, index) or_else nil
		if found == nil {
			return false
		}
		return found.kind == .Constant || index in p.state.vars || index in p.places || is_global(p, index)
	case ^ast.Selector_Expr:
		if index := entity_at(p.c, n.field.pos.offset); index >= 0 && entity(p.c, index).kind == .Constant {
			return true
		}
		return is_known_here(p, n.expr)
	case ^ast.Deref_Expr:
		return is_known_here(p, n.expr)
	case ^ast.Binary_Expr:
		#partial switch n.op.kind {
		case .Add, .Sub, .Mul:
			return is_known_here(p, n.left) && is_known_here(p, n.right)
		}
	case ^ast.Call_Expr:
		if callee, ok := callee_of(p.c, n); ok && callee.called == "len" && len(n.args) == 1 {
			return is_known_here(p, n.args[0])
		}
		return is_cast(p.c, n) && len(n.args) == 1 && is_known_here(p, n.args[0])
	}
	return false
}

@(private = "file")
Guesses :: struct {
	p:      ^Prover,
	prefix: string,
	list:   [dynamic]Guess,
}

@(private = "file")
guess :: proc(g: ^Guesses, name: string, format: string, args: ..any) {
	append(&g.list, Guess{key = fmt.aprintf("%s %s", g.prefix, name), term = fmt.aprintf(format, ..args)})
}

@(private = "file")
guesses_of :: proc(p: ^Prover, loop: ^Turning) -> []Guess {
	if p.refused != "" || p.state.dead {
		return {}
	}
	path := strings.builder_make()
	for step in p.inlined {
		fmt.sbprintf(&path, "%s:%d/", step.name, step.pos.offset)
	}
	g := Guesses{p = p, prefix = fmt.aprintf("%s%d", strings.to_string(path), loop.node.pos.offset)}
	guess_limits(&g, loop)
	for m in loop.measures {
		now := measure_term(p, m)
		if m.kind == .Object || m.kind == .End {
			guess(&g, fmt.aprintf("%s %v same", m.name, m.kind), "(= %s %s)", now, m.start)
			continue
		}
		label := fmt.aprintf("%s %v", m.name, m.kind)
		guess(&g, fmt.aprintf("%s up", label), "(<= %s %s)", m.start, now)
		guess(&g, fmt.aprintf("%s down", label), "(<= %s %s)", now, m.start)
		guess(&g, fmt.aprintf("%s natural", label), "(<= 0 %s)", now)
	}
	guess_pairs(&g, loop)
	guess_lengths(&g, loop)
	guess_struct_rules(&g)
	return g.list[:]
}

// The invariants of the structs that have a name here.
@(private = "file")
guess_struct_rules :: proc(g: ^Guesses) {
	p := g.p
	if len(p.all.rules) == 0 {
		return
	}
	seen: map[string]bool
	#reverse for name in p.names {
		if name.entity < 0 || seen[name.name] || name.name == "" {
			continue
		}
		seen[name.name] = true
		for clause in rules_of_variable(p.all, var_place(p, name.entity).type, name.name) {
			guess(g, fmt.aprintf("rule %s", clause.text), "%s", clause_term(p, clause))
		}
	}
}

@(private = "file")
guess_limits :: proc(g: ^Guesses, loop: ^Turning) {
	p := g.p
	turn := p.state.vars[loop.turn].term
	#partial switch loop.kind {
	case .Range:
		at := position(p, loop)
		if loop.backwards {
			guess(g, "limit", "(or (= %s 0) (<= %s (+ %s 1)))", turn, loop.low.term, at)
		} else if loop.high_expr == nil || is_known_here(p, loop.high_expr) {
			high := loop.high_expr == nil ? loop.high.term : quiet_val(p, loop.high_expr).term
			guess(g, "limit", "(or (= %s 0) (<= %s (+ %s %d)))", turn, at, high, loop.closed ? 1 : 0)
		}
	case .Elements, .Slice, .Text:
		guess(g, "limit", "(<= %s %s)", turn, over_length(p, loop))
	case .While:
		for e, i in parts_of(loop.cond, proc(n: ^ast.Node) -> ^ast.Expr {
			binary, ok := n.derived.(^ast.Binary_Expr)
			return ok ? binary : nil
		}) {
			binary := e.derived.(^ast.Binary_Expr)
			guess_condition(g, loop, binary.left, binary.right, binary.op.kind, i, "left")
			guess_condition(g, loop, binary.right, binary.left, mirrored(binary.op.kind), i, "right")
		}
	}
}

@(private = "file")
mirrored :: proc(op: tokenizer.Token_Kind) -> tokenizer.Token_Kind {
	#partial switch op {
	case .Lt:
		return .Gt
	case .Lt_Eq:
		return .Gt_Eq
	case .Gt:
		return .Lt
	case .Gt_Eq:
		return .Lt_Eq
	}
	return op
}

// `for i < n` stops at n if it goes one by one, and it may have started behind it.
@(private = "file")
guess_condition :: proc(g: ^Guesses, loop: ^Turning, a, b: ^ast.Expr, op: tokenizer.Token_Kind, at: int, side: string) {
	name := text_of(g.p.c, a)
	for m in loop.measures {
		if m.name != name || m.kind != .Number || !is_known_here(g.p, b) {
			continue
		}
		limit := quiet_val(g.p, b)
		if !is_whole_type(limit.type) {
			continue
		}
		now := measure_term(g.p, m)
		#partial switch op {
		case .Lt, .Not_Eq:
			guess(g, fmt.aprintf("%s below %d %s", name, at, side), "(or (= %s %s) (<= %s %s))", now, m.start, now, limit.term)
		case .Lt_Eq:
			guess(g, fmt.aprintf("%s below %d %s", name, at, side), "(or (= %s %s) (<= %s (+ %s 1)))", now, m.start, now, limit.term)
		}
		#partial switch op {
		case .Gt, .Not_Eq:
			guess(g, fmt.aprintf("%s above %d %s", name, at, side), "(or (= %s %s) (<= %s %s))", now, m.start, limit.term, now)
		case .Gt_Eq:
			guess(g, fmt.aprintf("%s above %d %s", name, at, side), "(or (= %s %s) (<= (- %s 1) %s))", now, m.start, limit.term, now)
		}
	}
}

@(private = "file")
guess_pairs :: proc(g: ^Guesses, loop: ^Turning) {
	for a, i in loop.measures {
		for b in loop.measures[i + 1:] {
			if a.kind == .Object || a.kind == .End || b.kind == .Object || b.kind == .End {
				continue
			}
			x, y := measure_term(g.p, a), measure_term(g.p, b)
			label := fmt.aprintf("%s %v, %s %v", a.name, a.kind, b.name, b.kind)
			guess(g, fmt.aprintf("%s together", label), "(= (- %s %s) (- %s %s))", x, a.start, y, b.start)
			guess(g, fmt.aprintf("%s slower", label), "(<= (- %s %s) (- %s %s))", x, a.start, y, b.start)
			guess(g, fmt.aprintf("%s faster", label), "(<= (- %s %s) (- %s %s))", y, b.start, x, a.start)
			guess(g, fmt.aprintf("%s against", label), "(= (+ %s %s) (+ %s %s))", x, y, a.start, b.start)
			guess(g, fmt.aprintf("%s below", label), "(<= %s %s)", x, y)
			guess(g, fmt.aprintf("%s above", label), "(<= %s %s)", y, x)
		}
	}
}

MOST_LENGTHS :: 4

// A number that is used as an index stays within what it indexes.
@(private = "file")
guess_lengths :: proc(g: ^Guesses, loop: ^Turning) {
	p := g.p
	names: map[string]bool
	for e in parts_of(loop.body, proc(n: ^ast.Node) -> ^ast.Expr {
		index, ok := n.derived.(^ast.Index_Expr)
		return ok ? index.expr : nil
	}) {
		name := text_of(p.c, e)
		if names[name] || len(names) == MOST_LENGTHS || !is_known_here(p, e) {
			continue
		}
		names[name] = true
		v := quiet_val(p, e)
		if v.type != nil && v.type.kind == .Pointer {
			v = read_place(p, {kind = .Heap, object = fmt.aprintf("(p_obj %s)", v.term), index = fmt.aprintf("(p_idx %s)", v.term), from = v.type.elem, type = v.type.elem}, e)
		}
		if v.type == nil || v.type.kind != .Slice && v.type.kind != .Array {
			continue
		}
		length := v.type.kind == .Array ? fmt.aprint(v.type.count) : fmt.aprintf("(s_len %s)", v.term)
		for m in loop.measures {
			if m.kind == .Number && m.entity != loop.turn {
				now := measure_term(p, m)
				guess(g, fmt.aprintf("%s within %s", m.name, name), "(<= %s %s)", now, length)
				guess(g, fmt.aprintf("%s inside %s", m.name, name), "(< %s %s)", now, length)
			}
		}
	}
}
