/*
freed: memory used, freed again or returned after `free` or `delete`.

Follows copies: after `q := p`, freeing either ends both. Setting the variable, to nil or anything else, ends the
fact. Comparing a freed pointer is allowed, as it does not touch the memory.
*/
package odin_lint

import "core:odin/ast"

Freed_Fact :: enum int {
	Alias, // `other` holds the same pointer
	Freed,
}

rule_freed :: proc(c: ^Check) {
	run_flow(c, freed_event)
}

freed_event :: proc(f: ^Flow, e: Event) {
	#partial switch e.kind {
	case .Write:
		freed_write(f, e)
	case .Read:
		fact, ok := f.state.facts[e.place]
		if !ok || fact.kind != int(Freed_Fact.Freed) {
			return
		}
		if e.use != .Compare && e.use != .Base && e.use != .Release {
			freed_report(f, e.node, fact)
		}
	case .Call:
		if target, ok := released(f.c, e.call); ok {
			place := place_of(f.c, target) or_break
			freed_release(f, e, target, place)
		} else {
			freed_builtin(f, e)
		}
	}
}

// `append(&list, x)` after `delete(list)`. Only the built-ins: any other procedure may set the variable up again.
freed_builtin :: proc(f: ^Flow, e: Event) {
	callee, ok := callee_of(f.c, e.call)
	if !ok || callee.pkg != "runtime" {
		return
	}
	for arg in e.call.args {
		unary := arg.derived.(^ast.Unary_Expr) or_continue
		place := place_of(f.c, unary.expr) or_continue
		fact := f.state.facts[place] or_continue
		if unary.op.kind == .And && fact.kind == int(Freed_Fact.Freed) {
			freed_report(f, unary.expr, fact)
		}
	}
}

freed_report :: proc(f: ^Flow, expr: ^ast.Expr, fact: Fact) {
	report(
		f.c,
		expr.pos,
		"`%s` is used here but %s freed on line %d",
		text_of(f.c, expr),
		fact.maybe ? "may have been" : "was",
		line_of(f.c, fact.at),
	)
}

freed_write :: proc(f: ^Flow, e: Event) {
	if !e.has_place || e.ranged {
		return
	}
	// The place holds something else now, so whatever was a copy of it no longer is.
	unlinked: [dynamic]Place
	for key, fact in f.state.facts {
		if fact.kind == int(Freed_Fact.Alias) && is_within(fact.other, e.place) {
			append(&unlinked, key)
		}
	}
	for key in unlinked {
		delete_key(&f.state.facts, key)
	}
	source, ok := place_of(f.c, e.rhs)
	if !ok || !owns_memory(type_of(f.c, e.rhs)) || is_within(source, e.place) {
		return
	}
	if e.has_fact && e.rhs_fact.kind == int(Freed_Fact.Alias) && is_within(e.rhs_fact.other, e.place) {
		return
	}
	f.state.facts[e.place] =
		e.has_fact ? e.rhs_fact : Fact{kind = int(Freed_Fact.Alias), at = e.node.pos.offset, other = source}
}

freed_release :: proc(f: ^Flow, e: Event, target: ^ast.Expr, place: Place) {
	fact, known := f.state.facts[place]
	if known && fact.kind == int(Freed_Fact.Freed) {
		report(
			f.c,
			e.node.pos,
			"`%s` is freed twice, %s on line %d",
			text_of(f.c, target),
			fact.maybe ? "on some paths first" : "first",
			line_of(f.c, fact.at),
		)
		return
	}
	for result in f.returning {
		if returned, ok := place_of(f.c, result); ok && returned == place {
			report(f.c, result.pos, "`%s` is returned here, but a `defer` frees it first", text_of(f.c, result))
		}
	}
	owner := known ? fact.other : place
	freed := Fact {
		kind = int(Freed_Fact.Freed),
		at   = e.node.pos.offset,
	}
	for key, other in f.state.facts {
		if key == owner || (other.kind == int(Freed_Fact.Alias) && other.other == owner) {
			f.state.facts[key] = freed
		}
	}
	f.state.facts[owner] = freed
	f.state.facts[place] = freed
}

owns_memory :: proc(type: string) -> bool {
	return is_pointer(type) || element_type(type) != "" || type == "string" || type == "cstring"
}
