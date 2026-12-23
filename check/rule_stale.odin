/*
stale: a pointer or slice used after its memory moved or was reused.

- `p := &list[i]`, `s := list[:]` or `for &x in list` over a `[dynamic]` array, then a built-in that can move or
  shift it. `pop` counts only for a pointer to the last element. After a `reserve` or a `make` with a capacity,
  `append` and `assign_at` are trusted.
- `p := &m[key]`, then an insert under another key, or `delete_key`, `clear` or `delete` on the same map.
- A value from `context.temp_allocator` used after `free_all(context.temp_allocator)`, or returned past a deferred
  `free_all` or a temp guard with no arguments.

Not seen: changes made by a called procedure, the same container under a second name, `x = v` through a stale
`for &x` variable, and pointers kept inside structs or arrays.
*/
package odin_lint

import "core:odin/ast"
import "core:strings"

@(private = "file")
Kind :: enum int {
	Reserved, // the container has spare capacity. Kept under the container's place with "#" added
	Element, // a `for &x` variable over `other`: an element, so copying `x` copies no reference
	Borrow, // points into `other`. `at` is the `other[...]` expression or the loop's container
	Borrow_Last, // the same, at the last element
	Temp, // holds temporary memory
	Moved, // `other` changed at `at`
	Released, // temporary memory, released at `at`
}

@(private = "file")
TEMP :: "context.temp_allocator"

rule_stale :: proc(c: ^Check) {
	run_flow(c, stale_event)
}

@(private = "file")
stale_event :: proc(f: ^Flow, e: Event) {
	#partial switch e.kind {
	case .Read:
		stale_read(f, e)
	case .Address:
		stale_address(f, e)
	case .Write:
		stale_write(f, e)
	case .Call:
		stale_call(f, e.call)
	case .Return:
		stale_return(f, e.results)
	}
}

// --- uses ---

@(private = "file")
stale_read :: proc(f: ^Flow, e: Event) {
	fact, ok := f.state.facts[e.place]
	if !ok || e.use == .Release {
		return
	}
	if e.use == .Compare && is_reference(type_of(f.c, e.node)) {
		return
	}
	stale_report(f, e.node, fact)
}

// `&x` of a `for &x` variable whose element moved.
@(private = "file")
stale_address :: proc(f: ^Flow, e: Event) {
	unary, is_unary := ast.unparen_expr(e.node).derived.(^ast.Unary_Expr)
	if !is_unary || !e.has_place {
		return
	}
	fact, ok := f.state.facts[e.place]
	if ok && fact.kind == int(Kind.Moved) && !is_reference(type_of(f.c, unary.expr)) {
		stale_report(f, unary.expr, fact)
	}
}

@(private = "file")
stale_report :: proc(f: ^Flow, expr: ^ast.Expr, fact: Fact) {
	line := line_of(f.c, fact.at)
	may := fact.maybe ? "may have " : ""
	#partial switch Kind(fact.kind) {
	case .Moved:
		report(
			f.c,
			expr.pos,
			"`%s` points into `%s`, which `%s` on line %d %schanged: take it again after that line",
			text_of(f.c, expr),
			place_name(f.c, fact.other),
			cause_text(f.c, fact.at),
			line,
			may,
		)
	case .Released:
		report(
			f.c,
			expr.pos,
			"`%s` is temporary memory that `free_all` on line %d %sreleased: copy it with another allocator first",
			text_of(f.c, expr),
			line,
			may,
		)
	}
}

@(private = "file")
place_name :: proc(c: ^Check, place: Place) -> string {
	return strings.concatenate({entity(c, place.entity).name, place.path})
}

// The source from `at` to the end of its line, without a trailing comment or brace.
@(private = "file")
cause_text :: proc(c: ^Check, at: int) -> string {
	rest := c.file.src[at:]
	if end := strings.index_byte(rest, '\n'); end >= 0 {
		rest = rest[:end]
	}
	if end := strings.index(rest, "//"); end >= 0 {
		rest = rest[:end]
	}
	return strings.trim_right(rest, " \t\r}")
}

// --- assignments ---

@(private = "file")
stale_write :: proc(f: ^Flow, e: Event) {
	if !e.has_place {
		map_insert_at(f, e.node)
		return
	}
	drop_borrows_of(f, container_of(e.place))
	if e.ranged {
		if e.by_ref {
			bind_reference(f, e)
		}
		return
	}
	if e.rhs == nil {
		return
	}
	if has_capacity(f.c, e.rhs) && e.result == 0 {
		set_reserved(f, e.place, e.rhs.pos.offset)
	}
	if fact, ok := value_fact(f, e); ok {
		f.state.facts[e.place] = fact
	}
}

// The fact a target gets from what is assigned to it.
@(private = "file")
value_fact :: proc(f: ^Flow, e: Event) -> (fact: Fact, ok: bool) {
	rhs := unwrap(e.rhs)
	type := type_of(f.c, e.node)
	if call, is_call := rhs.derived.(^ast.Call_Expr); is_call {
		if fact, ok = entry_borrow(f, call, e.result); ok {
			return
		}
	}
	if e.result != 0 {
		return
	}
	if is_temp_call(f.c, rhs) && (type == "" || owns_memory(type)) {
		return {kind = int(Kind.Temp), at = rhs.pos.offset}, true
	}
	if e.has_fact && e.rhs_fact.kind >= int(Kind.Borrow) && e.rhs_fact.kind <= int(Kind.Temp) {
		// copying a `for &x` variable copies the element, not the reference
		return e.rhs_fact, owns_memory(type)
	}
	#partial switch v in rhs.derived {
	case ^ast.Unary_Expr:
		if v.op.kind == .And {
			return reach(f, v.expr)
		}
	case ^ast.Slice_Expr:
		return reach(f, rhs)
	}
	return
}

// `map_insert` and `map_entry` give pointers into the map.
@(private = "file")
entry_borrow :: proc(f: ^Flow, call: ^ast.Call_Expr, result: int) -> (fact: Fact, ok: bool) {
	callee := callee_of(f.c, call) or_return
	if callee.pkg != "runtime" || len(call.args) == 0 {
		return
	}
	switch callee.called {
	case "map_insert":
		if result != 0 {
			return
		}
	case "map_entry":
		if result > 1 {
			return
		}
	case:
		return
	}
	place := argument_place(f.c, call.args[0]) or_return
	return {kind = int(Kind.Borrow), at = call.pos.offset, other = place}, true
}

@(private = "file")
bind_reference :: proc(f: ^Flow, e: Event) {
	over := ast.unparen_expr(e.rhs)
	type := strings.trim_prefix(type_of(f.c, over), "^")
	array := strings.has_prefix(type, "[dynamic]")
	if array || strings.has_prefix(type, "map[") {
		place, ok := place_of(f.c, over)
		if ok && e.result == (array ? 0 : 1) {
			f.state.facts[e.place] = {
				kind  = int(Kind.Element),
				at    = over.pos.offset,
				other = container_of(place),
			}
		}
		return
	}
	if fact, ok := reach(f, over); ok && e.result == 0 {
		f.state.facts[e.place] = fact
	}
}

// What the memory of an addressable expression or a slice belongs to.
@(private = "file")
reach :: proc(f: ^Flow, expr: ^ast.Expr) -> (fact: Fact, ok: bool) {
	#partial switch e in expr.derived {
	case ^ast.Paren_Expr:
		return reach(f, e.expr)
	case ^ast.Ident:
		if place, found := place_of(f.c, expr); found {
			if own, has := f.state.facts[place]; has && own.kind == int(Kind.Element) {
				own.kind = int(Kind.Borrow)
				return own, true
			}
		}
		if !is_reference(type_of(f.c, expr)) {
			return held(f, expr)
		}
	case ^ast.Deref_Expr:
		return held(f, e.expr)
	case ^ast.Selector_Expr:
		if is_pointer(type_of(f.c, e.expr)) {
			return held(f, e.expr)
		}
		return reach(f, e.expr)
	case ^ast.Index_Expr:
		return reach_inside(f, expr, e.expr, e.index)
	case ^ast.Slice_Expr:
		return reach_inside(f, expr, e.expr, nil)
	}
	return
}

// `base[...]`: a growing container starts a borrow, a fixed array is part of its owner, a slice carries its own.
@(private = "file")
reach_inside :: proc(f: ^Flow, whole, base, index: ^ast.Expr) -> (fact: Fact, ok: bool) {
	type := strings.trim_prefix(type_of(f.c, base), "^")
	if strings.has_prefix(type, "[dynamic]") || strings.has_prefix(type, "map[") {
		place := place_of(f.c, base) or_return
		kind := index != nil && is_last(f.c, base, index) ? Kind.Borrow_Last : Kind.Borrow
		return {kind = int(kind), at = whole.pos.offset, other = container_of(place)}, true
	}
	if strings.has_prefix(type, "[]") || is_pointer(type) {
		return held(f, base)
	}
	if strings.has_prefix(type, "[") && !strings.has_prefix(type, "[dynamic") {
		return reach(f, base)
	}
	return
}

@(private = "file")
held :: proc(f: ^Flow, expr: ^ast.Expr) -> (fact: Fact, ok: bool) {
	place := place_of(f.c, expr) or_return
	fact = f.state.facts[place] or_return
	return fact, fact.kind >= int(Kind.Borrow) && fact.kind <= int(Kind.Temp)
}

@(private = "file")
is_last :: proc(c: ^Check, base, index: ^ast.Expr) -> bool {
	written, _ := strings.remove_all(text_of(c, index), " ")
	return written == strings.concatenate({"len(", text_of(c, base), ")-1"})
}

// A variable that holds a list by pointer and the list itself are one container.
@(private = "file")
container_of :: proc(place: Place) -> Place {
	return {place.entity, strings.trim_suffix(place.path, "^")}
}

// The container got a new value, so what pointed into the old one no longer follows it.
@(private = "file")
drop_borrows_of :: proc(f: ^Flow, written: Place) {
	gone: [dynamic]Place
	for key, fact in f.state.facts {
		if is_borrow(fact) && is_within(fact.other, written) {
			append(&gone, key)
		}
	}
	for key in gone {
		delete_key(&f.state.facts, key)
	}
}

@(private = "file")
is_borrow :: proc(fact: Fact) -> bool {
	return fact.kind >= int(Kind.Element) && fact.kind <= int(Kind.Borrow_Last)
}

// `m[key] = value`. Writing the key that was borrowed moves nothing.
@(private = "file")
map_insert_at :: proc(f: ^Flow, target: ^ast.Expr) {
	index, is_index := ast.unparen_expr(target).derived.(^ast.Index_Expr)
	if !is_index || !strings.has_prefix(strings.trim_prefix(type_of(f.c, index.expr), "^"), "map[") {
		return
	}
	place, ok := place_of(f.c, index.expr)
	if !ok {
		return
	}
	written := text_of(f.c, index)
	container := container_of(place)
	for _, &fact in f.state.facts {
		if !is_borrow(fact) || fact.other != container {
			continue
		}
		if !strings.has_prefix(f.c.file.src[fact.at:], written) {
			fact = {kind = int(Kind.Moved), at = target.pos.offset, other = container}
		}
	}
}

// --- calls ---

@(private = "file")
stale_call :: proc(f: ^Flow, call: ^ast.Call_Expr) {
	callee, ok := callee_of(f.c, call)
	if !ok || callee.pkg != "runtime" || len(call.args) == 0 {
		return
	}
	if callee.called == "free_all" {
		if text_of(f.c, call.args[0]) == TEMP {
			release_temp(f, call.pos.offset)
		}
		return
	}
	released_builtin(f, call)
	place, found := argument_place(f.c, call.args[0])
	if !found {
		return
	}
	switch callee.called {
	case "append", "append_elems", "append_nothing", "append_string", "non_zero_append", "assign_at", "map_insert", "map_entry", "map_upsert":
		if reserved_key(place) not_in f.state.facts {
			move(f, call, place, false)
		}
	case "inject_at", "resize", "non_zero_resize", "ordered_remove", "unordered_remove", "remove_range", "pop_front", "pop_front_safe", "clear", "delete_key":
		move(f, call, place, false)
	case "pop", "pop_safe":
		move(f, call, place, true)
	case "shrink", "delete":
		move(f, call, place, false)
		delete_key(&f.state.facts, reserved_key(place))
	case "reserve", "non_zero_reserve":
		move(f, call, place, false)
		set_reserved(f, place, call.pos.offset)
	}
}

// `append(&list, x)` where `list` itself was in released temporary memory.
@(private = "file")
released_builtin :: proc(f: ^Flow, call: ^ast.Call_Expr) {
	unary, is_unary := call.args[0].derived.(^ast.Unary_Expr)
	if !is_unary || unary.op.kind != .And {
		return
	}
	place, ok := place_of(f.c, unary.expr)
	if !ok {
		return
	}
	if fact, found := f.state.facts[place]; found && fact.kind == int(Kind.Released) {
		stale_report(f, unary.expr, fact)
	}
}

// The container a built-in is given, as `&list` or as a pointer to it.
@(private = "file")
argument_place :: proc(c: ^Check, arg: ^ast.Expr) -> (place: Place, ok: bool) {
	expr := ast.unparen_expr(arg)
	if unary, is_unary := expr.derived.(^ast.Unary_Expr); is_unary && unary.op.kind == .And {
		expr = unary.expr
	}
	place = place_of(c, expr) or_return
	return container_of(place), true
}

@(private = "file")
move :: proc(f: ^Flow, call: ^ast.Call_Expr, container: Place, last_only: bool) {
	for _, &fact in f.state.facts {
		hit := fact.kind == int(Kind.Borrow_Last) || (!last_only && is_borrow(fact))
		if hit && fact.other == container {
			fact = {kind = int(Kind.Moved), at = call.pos.offset, other = container}
		}
	}
}

@(private = "file")
release_temp :: proc(f: ^Flow, at: int) {
	gone: [dynamic]Place
	for key, fact in f.state.facts {
		#partial switch Kind(fact.kind) {
		case .Temp:
			append(&gone, key)
		case .Element, .Borrow, .Borrow_Last:
			if owner, ok := f.state.facts[fact.other]; ok && owner.kind == int(Kind.Temp) {
				append(&gone, key)
			}
		}
	}
	for key in gone {
		maybe := f.state.facts[key].maybe
		f.state.facts[key] = {kind = int(Kind.Released), at = at, maybe = maybe}
	}
}

@(private = "file")
reserved_key :: proc(place: Place) -> Place {
	return {place.entity, strings.concatenate({strings.trim_suffix(place.path, "^"), "#"})}
}

@(private = "file")
set_reserved :: proc(f: ^Flow, place: Place, at: int) {
	f.state.facts[reserved_key(place)] = {kind = int(Kind.Reserved), at = at}
}

// `make([dynamic]T, length, capacity)` or `make(map[K]V, capacity)`.
@(private = "file")
has_capacity :: proc(c: ^Check, expr: ^ast.Expr) -> bool {
	call := unwrap(expr).derived.(^ast.Call_Expr) or_return
	callee := callee_of(c, call) or_return
	if callee.pkg != "runtime" || callee.called != "make" || len(call.args) == 0 {
		return false
	}
	at := strings.has_prefix(text_of(c, call.args[0]), "map[") ? 1 : 2
	if len(call.args) <= at {
		return false
	}
	capacity := call.args[at]
	return text_of(c, capacity) != TEMP && !strings.has_suffix(type_of(c, capacity), "Allocator")
}

// --- temporary memory ---

@(private = "file")
unwrap :: proc(expr: ^ast.Expr) -> ^ast.Expr {
	out := expr
	for out != nil {
		#partial switch e in out.derived {
		case ^ast.Paren_Expr:
			out = e.expr
		case ^ast.Or_Else_Expr:
			out = e.x
		case ^ast.Or_Return_Expr:
			out = e.expr
		case ^ast.Selector_Call_Expr:
			out = e.call
		case:
			return out
		}
	}
	return out
}

// A call whose result is allocated with the temp allocator.
@(private = "file")
is_temp_call :: proc(c: ^Check, expr: ^ast.Expr) -> bool {
	call := unwrap(expr).derived.(^ast.Call_Expr) or_return
	callee := callee_of(c, call) or_return
	if callee.pkg == "fmt" {
		if strings.has_prefix(callee.called, "tprint") || strings.has_prefix(callee.called, "ctprint") {
			return true
		}
	}
	switch callee.pkg {
	case "runtime":
		switch callee.called {
		case "make", "new", "new_clone":
		case:
			return false
		}
	case "fmt", "strings", "slice":
	case:
		return false
	}
	for arg in call.args {
		value := arg
		if field, ok := arg.derived.(^ast.Field_Value); ok {
			value = field.value
		}
		if text_of(c, value) == TEMP {
			return true
		}
	}
	return false
}

@(private = "file")
stale_return :: proc(f: ^Flow, results: []^ast.Expr) {
	if len(results) == 0 || !temp_ends_at(f, results[0].pos.offset) {
		return
	}
	for result in results {
		expr := unwrap(result)
		if literal, ok := expr.derived.(^ast.Comp_Lit); ok {
			for elem in literal.elems {
				field, is_field := elem.derived.(^ast.Field_Value)
				return_temp(f, is_field ? field.value : elem)
			}
			continue
		}
		return_temp(f, expr)
	}
}

@(private = "file")
return_temp :: proc(f: ^Flow, expr: ^ast.Expr) {
	temp := is_temp_call(f.c, expr) && owns_memory(type_of(f.c, expr))
	value := expr
	if slice, ok := value.derived.(^ast.Slice_Expr); ok {
		value = slice.expr
	}
	type := type_of(f.c, expr)
	if type == "" {
		type = type_of(f.c, value) // a slice has the type of what it slices, near enough
	}
	if place, ok := place_of(f.c, value); ok && owns_memory(type) {
		fact, found := f.state.facts[place]
		temp ||= found && fact.kind == int(Kind.Temp)
	}
	if temp {
		report(
			f.c,
			expr.pos,
			"`%s` is temporary memory released as this procedure returns: allocate it with the caller's allocator",
			text_of(f.c, expr),
		)
	}
}

@(private = "file")
Scope_Search :: struct {
	c:     ^Check,
	at:    int,
	found: bool,
}

// Whether a block around `at` has, before it, a deferred `free_all` of temporary memory or a temp guard.
@(private = "file")
temp_ends_at :: proc(f: ^Flow, at: int) -> bool {
	search := Scope_Search{f.c, at, false}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		search := (^Scope_Search)(v.data)
		if search.at < node.pos.offset || search.at >= node.end.offset {
			return nil
		}
		#partial switch n in node.derived {
		case ^ast.Proc_Lit:
			return nil
		case ^ast.Block_Stmt:
			search.found ||= ends_temp(search.c, n.stmts, search.at)
		case ^ast.Case_Clause:
			search.found ||= ends_temp(search.c, n.body, search.at)
		}
		return v
	}
	v := ast.Visitor{visit, &search}
	ast.walk(&v, f.lit.body)
	return search.found
}

@(private = "file")
ends_temp :: proc(c: ^Check, stmts: []^ast.Stmt, before: int) -> bool {
	for stmt in stmts {
		if stmt.pos.offset >= before {
			break
		}
		#partial switch s in stmt.derived {
		case ^ast.Defer_Stmt:
			written := text_of(c, s.stmt)
			if strings.contains(written, "free_all(" + TEMP + ")") {
				return true
			}
		case ^ast.Expr_Stmt:
			if strings.has_suffix(text_of(c, s.expr), "DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()") {
				return true
			}
		}
	}
	return false
}

// A pointer or a slice: a value that refers to memory it does not hold.
@(private = "file")
is_reference :: proc(type: string) -> bool {
	return is_pointer(type) || strings.has_prefix(type, "[]")
}
