package odin_lint

import "core:fmt"
import "core:odin/ast"
import tf "core:odin/tool-format"
import "core:strings"

/*
Calls of code that the prover does not look at.

Code of Odin's own library is taken at its word: it changes only what its arguments lead to. Of any other, a callback or
a foreign procedure, nothing is known, so afterwards all memory and all globals can hold anything. What the variables of
the procedure hold stays, as no other code gets at those.
*/

Unseen :: struct {
	using callee: Callee, // of a value only the type is known for certain
	text:    string, // as it is written at the call
	library: bool,
	value:   bool, // a variable or a field holds the procedure, so it can be nil
}

/*
Memory and globals as they are after an unseen call, for all that has no value of its own in a state. They get their
names when they are first looked at. The memory at the start of the procedure is nil.
*/
Epoch :: struct {
	number: int,
	cond:   string, // where two paths meet: true on the way from `a`
	a, b:   ^Epoch,
	joined: map[string]string, // the names given so far
}

// What `call` calls, when the prover cannot see its code.
unseen_call :: proc(all: ^Prove, c: ^Check, call: ^ast.Call_Expr) -> (u: Unseen, ok: bool) {
	if is_cast(c, call) {
		return
	}
	u.text = text_of(c, call.expr)
	if callee, known := callee_of(c, call); known {
		e := entity(c, callee.entity) or_return
		if e.kind == .Builtin || callee.pkg == "runtime" || callee.entity in all.procs {
			return
		}
		u.callee = callee
		u.value = e.kind == .Variable
		u.library = e.kind == .Procedure && e.file >= 0 && all.library != "" && strings.has_prefix(c.sem.files[e.file], all.library)
		return u, true
	}
	u.type = type_of(c, ast.unparen_expr(call.expr))
	for _ in 0 ..< 8 {
		if strings.has_prefix(u.type, "proc") {
			u.value = true
			return u, true
		}
		u.type = all.types.names[u.type] or_return
	}
	return
}

// The folder of Odin's own packages, found by the one that every program has.
library_folder :: proc(all: ^Prove, files: []string) -> string {
	BASE :: "/base/runtime/"
	for file in files {
		if at := strings.index(file, BASE); at >= 0 {
			return file[:at + 1]
		}
	}
	return ""
}

@(private = "file")
params_of :: proc(type: string) -> []string {
	open := strings.index_byte(type, '(')
	if open < 0 {
		return nil
	}
	close := matching_paren(type, open)
	return close < 0 ? nil : split_top(type[open + 1:close])
}

// The type of the parameter that argument `i` is for, "" when it is not known.
@(private = "file")
param_text :: proc(params: []string, i: int) -> string {
	for param, j in params {
		if strings.has_prefix(param, "..") {
			return param[2:]
		}
		if i == j {
			return param
		}
	}
	return ""
}

unseen_effects :: proc(r: ^Region, u: Unseen, call: ^ast.Call_Expr) {
	r.effects.makes = true
	if !u.library {
		r.effects.anything = true
		for result in results_of(u.type) {
			r.effects.gives[result] = true
		}
		return
	}
	if is_harmless(u.callee) || only_looks(u) {
		return
	}
	params := params_of(u.type)
	for arg, i in call.args {
		if pair, named := arg.derived.(^ast.Field_Value); named {
			if !is_side_argument(pair) {
				reach_argument(r, pair.value, type_in(r, pair.value))
			}
			continue
		}
		text := param_text(params, i)
		if text == "any" && u.pkg == "fmt" {
			continue // it prints them
		}
		// Of a generic parameter the argument says what it is.
		type := strings.contains(text, "$") ? type_in(r, arg) : ptype_of(&r.all.types, text)
		reach_argument(r, arg, type)
	}
}

@(private = "file")
is_side_argument :: proc(pair: ^ast.Field_Value) -> bool {
	name, ok := pair.field.derived.(^ast.Ident)
	return ok && (name.name == "loc" || strings.has_suffix(name.name, "allocator") || name.name == "logger")
}

// Library procedures that write to nothing, though their arguments could be written to.
@(private = "file")
only_looks :: proc(u: Unseen) -> bool {
	switch u.pkg {
	case "endian":
		return strings.has_prefix(u.called, "get_") || strings.has_prefix(u.called, "unchecked_get_")
	case "slice":
		switch u.called {
		case "contains", "linear_search", "linear_search_reverse", "binary_search", "equal", "simple_equal", "has_prefix", "has_suffix",
		     "is_empty", "length", "min", "max", "min_max", "count", "is_sorted", "prefix_length", "suffix_length", "first", "last", "get",
		     "clone", "concatenate":
			return true
		}
	}
	return false
}

@(private = "file")
reach_argument :: proc(r: ^Region, arg: ^ast.Expr, type: ^PType) {
	#partial switch _ in ast.unparen_expr(arg).derived {
	case ^ast.Implicit_Selector_Expr, ^ast.Basic_Lit:
		return // a constant
	}
	seen: map[^PType]bool
	if whole, is_part := part_write(r, arg, type); is_part {
		if !is_apart(r, arg) {
			add_write(r, whole)
		}
		reach(r, type.elem, ANYWHERE, &seen)
		return
	}
	reach(r, type, root_of(r, arg), &seen)
}

@(private = "file")
is_apart :: proc(r: ^Region, arg: ^ast.Expr) -> bool {
	for part in r.apart {
		if part.node == arg {
			return true
		}
	}
	return false
}

// Adds writes to all that a value of the type leads to. `root` is where it comes from.
@(private = "file")
reach :: proc(r: ^Region, type: ^PType, root: Root, seen: ^map[^PType]bool) {
	if type == nil {
		r.effects.anything = true
		return
	}
	if seen[type] && root == ANYWHERE {
		return
	}
	seen[type] = root == ANYWHERE
	#partial switch type.kind {
	case .Struct:
		if is_plain_name(type.name) {
			return
		}
		for f in type.fields {
			reach(r, f.type, below(root, f.name), seen)
		}
	case .Array:
		reach(r, type.elem, ANYWHERE, seen)
	case .Slice, .Pointer:
		if type.string_like {
			return
		}
		add_write(r, {heap = type.elem.name, root = root, grows = type.dynamic_array})
		if type.elem.kind == .Array {
			add_write(r, {heap = type.elem.elem.name, root = ANYWHERE}) // where an array is that has an object of its own
		}
		reach(r, type.elem, ANYWHERE, seen)
	case .Unknown:
		reach_unknown(r, type, seen)
	}
}

@(private = "file")
reach_unknown :: proc(r: ^Region, type: ^PType, seen: ^map[^PType]bool) {
	made_of := r.all.types.names[type.name] or_else type.name
	switch {
	case type.inexact || is_plain_name(type.name):
	case strings.has_prefix(type.name, "[^]"):
		elem := ptype_of(&r.all.types, type.name[3:])
		add_write(r, {heap = elem.name, root = ANYWHERE})
		reach(r, elem, ANYWHERE, seen)
	case strings.has_prefix(made_of, "union"):
		open := strings.index_byte(made_of, '{')
		if open < 0 {
			r.effects.anything = true
			return
		}
		for member in split_top(strings.trim_suffix(made_of[open + 1:], "}")) {
			reach(r, ptype_of(&r.all.types, member), ANYWHERE, seen)
		}
	case:
		r.effects.anything = true
	}
}

// Types that no writing goes through, or whose code does not touch the data of the program.
@(private = "file")
is_plain_name :: proc(name: string) -> bool {
	switch name {
	case "typeid", "cstring", "cstring16", "Allocator", "runtime.Allocator", "Logger", "runtime.Logger", "Source_Code_Location",
	     "runtime.Source_Code_Location", "Byte_Order", "endian.Byte_Order":
		return true
	}
	return false
}

unseen_vals :: proc(p: ^Prover, u: Unseen, call: ^ast.Call_Expr) -> []Val {
	if u.value {
		v := val_of(p, call.expr)
		zero, ok := zero_of(v.type)
		if p.refused == "" && ok {
			must(p, fmt.aprintf("(not (= %s %s))", v.term, zero), call, "`%s` can be nil", u.text)
		}
	}
	params := params_of(u.type)
	args: [dynamic]Val
	parts: [dynamic]Loan
	for arg, i in call.args {
		append(&args, look_at_argument(p, arg, param_text(params, i), &parts))
	}
	if p.refused != "" || p.state.dead {
		return {}
	}
	types: [dynamic]^PType
	for result in results_of(u.type) {
		type := ptype_of(p.types, result)
		if strings.contains(result, "$") {
			if type = bound_type(p, u.type, result, args[:]); type == nil {
				return one(refuse_proof(p, call, "the prover does not know the type of `%s`", short_text(p, call)))
			}
		}
		append(&types, type)
	}
	if u.library {
		p.trusts[u.text] = true
	}
	effects := effects_in(p.all, p.c, {call}, parts[:])
	havoc(p, &effects, call)
	if u.library && !is_harmless(u.callee) && !only_looks(u) {
		for part in parts {
			write_unknown(p, part)
		}
	}
	if len(types) == 1 && types[0].name == "!" {
		p.state.dead = true
		return {}
	}
	vals: [dynamic]Val
	for type in types {
		append(&vals, unknown_val(p, type, "given"))
	}
	return vals[:]
}

// The part has any value now. Of an array only the range that was given away.
@(private = "file")
write_unknown :: proc(p: ^Prover, part: Loan) {
	if p.state.dead || p.refused != "" {
		return
	}
	v := unknown_val(p, part.place.type, "given")
	if part.low != "" {
		old := read_place(p, part.place, part.node)
		FORM :: "(forall ((k Int)) (! (or (<= %s k (- %s 1)) (= (select %s k) (select %s k))) :pattern ((select %s k))))"
		fact(p, fmt.aprintf(FORM, part.low, part.high, v.term, old.term, v.term))
	}
	write_place(p, part.place, v, part.node)
}

// Works out an argument, for what can go wrong in it. Adds it to `parts` when it leads to a part of something bigger.
@(private = "file")
look_at_argument :: proc(p: ^Prover, given: ^ast.Expr, text: string, parts: ^[dynamic]Loan) -> Val {
	arg, param := given, text
	if pair, named := arg.derived.(^ast.Field_Value); named {
		arg, param = pair.value, ""
	}
	inner := ast.unparen_expr(arg)
	#partial switch n in inner.derived {
	case ^ast.Proc_Lit, ^ast.Implicit, ^ast.Implicit_Selector_Expr:
		return {}
	case ^ast.Basic_Lit:
		if n.tok.kind == .String {
			return {}
		}
	case ^ast.Ident, ^ast.Selector_Expr:
		if e := named_entity(p.c, inner); e != nil && (e.kind == .Procedure || e.kind == .Type) {
			return {}
		}
		if place, is_name := named_place(p, inner); is_name {
			add_part(parts, {place = place, node = arg})
			return {type = ptype_of(p.types, fmt.aprintf("^%s", place.type.name))}
		}
	}
	if whole := addressed(arg); whole != nil {
		place := pplace_of(p, whole)
		add_part(parts, {place = place, node = arg})
		return {type = ptype_of(p.types, fmt.aprintf("^%s", place.type.name))}
	}
	if loan, is_cut := cut_loan(p, arg, nil); is_cut {
		add_part(parts, loan)
		return {type = p.refused == "" ? ptype_of(p.types, fmt.aprintf("[]%s", loan.place.type.elem.name)) : nil}
	}
	open := param == "" || strings.contains(param, "$") || param == "any"
	return val_of(p, arg, open ? nil : ptype_of(p.types, param))
}

@(private = "file")
add_part :: proc(parts: ^[dynamic]Loan, part: Loan) {
	if part.place.kind == .Var || part.place.kind == .Heap && (len(part.place.path) > 0 || part.low != "") {
		append(parts, part)
	}
}

@(private = "file")
named_entity :: proc(c: ^Check, e: ^ast.Expr) -> ^tf.Entity {
	#partial switch n in e.derived {
	case ^ast.Ident:
		return entity(c, entity_at(c, n.pos.offset)) or_else nil
	case ^ast.Selector_Expr:
		return entity(c, entity_at(c, n.field.pos.offset)) or_else nil
	}
	return nil
}

// Forgets all memory and all globals.
havoc_all :: proc(p: ^Prover) {
	p.epochs += 1
	p.state.epoch = new(Epoch)
	p.state.epoch.number = p.epochs
	p.state.heaps = nil
	for index in sorted_keys(p.state.vars) {
		if is_global(p, index) {
			delete_key(&p.state.vars, index)
		}
	}
}

join_epochs :: proc(p: ^Prover, a, b: PState) -> ^Epoch {
	if a.epoch == b.epoch {
		return a.epoch
	}
	p.epochs += 1
	n := new(Epoch)
	n^ = {number = p.epochs, cond = a.pc, a = a.epoch, b = b.epoch}
	return n
}

// What `name` held when the epoch began.
first_term :: proc(p: ^Prover, epoch: ^Epoch, name, sort: string) -> string {
	if epoch == nil || epoch.cond == "" {
		full := smt_name(epoch == nil ? "" : fmt.aprintf("after %d, ", epoch.number), name)
		if full not_in p.declared {
			p.declared[full] = true
			write(p, "(declare-const %s %s)", full, sort)
		}
		return full
	}
	if known, ok := epoch.joined[name]; ok {
		return known
	}
	a, b := first_term(p, epoch.a, name, sort), first_term(p, epoch.b, name, sort)
	term := a == b ? a : name_term(p, sort, fmt.aprintf("(ite %s %s %s)", epoch.cond, a, b), "join")
	epoch.joined[name] = term
	return term
}

// The arguments for a parameter that takes any number of them, as the slice that the procedure gets.
gathered :: proc(p: ^Prover, args: []^ast.Expr, type: ^PType, call: ^ast.Call_Expr) -> Val {
	zero, ok := zero_of(type.elem)
	if !ok {
		return refuse_proof(p, call, "the prover does not know what an empty `%s` is", type.elem.name)
	}
	stores := strings.builder_make()
	defer strings.builder_destroy(&stores)
	count := 0
	for arg in args {
		if _, named := arg.derived.(^ast.Field_Value); named {
			break
		}
		if inner, is_call := ast.unparen_expr(arg).derived.(^ast.Call_Expr); is_call && len(result_types(p.c, inner)) > 1 {
			return refuse_proof(p, arg, "the results of a call are passed on as several arguments")
		}
		v: Val
		if type.elem.name == "any" {
			parts: [dynamic]Loan // only looked at: `any` is for printing
			look_at_argument(p, arg, "any", &parts)
			v = unknown_val(p, type.elem, "any")
		} else {
			v = convert(p, val_of(p, arg, type.elem), type.elem, arg)
		}
		fmt.sbprintf(&stores, " %d %s)", count, v.term)
		count += 1
	}
	if count == 0 {
		return {term = "(slice 0 0 0)", type = type}
	}
	object := new_object(p)
	row := fmt.aprintf(
		"%s((as const (Array Int %s)) %s)%s", strings.repeat("(store ", count), type.elem.sort, zero, strings.to_string(stores),
	)
	defer delete(row)
	set_heap(p, type.elem, fmt.aprintf("(store %s %s %s)", heap_of(p, type.elem), object, row))
	return {term = name_term(p, "Slice", fmt.aprintf("(slice %s 0 %d)", object, count), "given"), type = type}
}
