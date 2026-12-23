/*
nil: a pointer that can be nil, followed before anything looked at it. Rust has no such pointer: it returns an Option.

Two sources: a procedure whose only result is a pointer and that says `return nil` somewhere (see `has_return_nil`), and `&m[key]` on a map,
which is nil when the key is missing. A comparison, a copy or passing the pointer on ends the fact, as the check may
be there. `&m[key]` is left alone when the procedure looked the key up, stored it or loops over the map before.

Does not see: a nil that comes out of a variable or a named result, or a procedure that hands on the nil of another.
*/
package odin_lint

import "core:odin/ast"
import "core:strings"

rule_nil :: proc(c: ^Check) {
	run_flow(c, nil_event)
}

nil_event :: proc(f: ^Flow, e: Event) {
	#partial switch e.kind {
	case .Write:
		if !e.has_place || e.ranged || e.several || e.rhs == nil || !is_pointer(type_of(f.c, e.node)) {
			return
		}
		if cause := nil_source(f, e.rhs); cause != "" {
			f.state.facts[e.place] = Fact{at = e.rhs.pos.offset}
		}
	case .Read:
		fact, known := f.state.facts[e.place]
		if !known {
			return
		}
		delete_key(&f.state.facts, e.place)
		if e.use != .Deref && e.use != .Index {
			return
		}
		report(
			f.c,
			e.node.pos,
			"`%s` is followed here, but it can be nil: %s on line %d",
			text_of(f.c, e.node),
			nil_source_at[fact.at],
			line_of(f.c, fact.at),
		)
	case .Call:
		if e.use != .Deref && e.use != .Index {
			return
		}
		if cause := nil_source(f, e.call); cause != "" {
			report(f.c, e.call.pos, "the result is followed here, but it can be nil: %s", cause)
		}
	}
}

// What to say about a value that can be nil, by the offset of the value. Filled by `nil_source`.
@(private = "file")
nil_source_at: map[int]string

// Why a value can be nil, "" when it cannot or this does not know.
@(private = "file")
nil_source :: proc(f: ^Flow, value: ^ast.Expr) -> (cause: string) {
	#partial switch e in ast.unparen_expr(value).derived {
	case ^ast.Call_Expr:
		callee, ok := callee_of(f.c, e)
		if !ok || !declared_of(f.c, callee.entity).can_be_nil {
			return
		}
		cause = strings.concatenate({"`", callee.called, "` has a `return nil`"})
	case ^ast.Unary_Expr:
		index, ok := ast.unparen_expr(e.expr).derived.(^ast.Index_Expr)
		if e.op.kind != .And || !ok || !is_map(type_of(f.c, index.expr)) || is_key_known(f, index) {
			return
		}
		cause = strings.concatenate({"the key may not be in `", text_of(f.c, index.expr), "`"})
	}
	if cause != "" {
		nil_source_at[value.pos.offset] = cause
	}
	return
}

@(private = "file")
is_map :: proc(type: string) -> bool {
	return strings.has_prefix(strings.trim_prefix(type, "^"), "map[")
}

// Whether the procedure, before `m[key]`, has `in m`, a loop over `m` included, or another `m[key]`. By text.
@(private = "file")
is_key_known :: proc(f: ^Flow, index: ^ast.Index_Expr) -> bool {
	before := f.c.file.src[f.lit.pos.offset:index.pos.offset]
	container := text_of(f.c, index.expr)
	return(
		strings.contains(before, strings.concatenate({"in ", container})) ||
		strings.contains(before, text_of(f.c, index)) ||
		strings.contains(before, strings.concatenate({"map_insert(&", container})) \
	)
}
