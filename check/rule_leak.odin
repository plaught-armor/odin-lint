/*
leak: memory a procedure allocates with the default allocator and then loses. A local set from `new`, `make`,
`strings.clone`, `fmt.aprintf` and the like is reported when some path leaves the procedure with it neither freed nor
handed on, or when it is overwritten.

Handed on means: returned, stored anywhere but a plain local, copied, sliced into something, its address taken, or
passed to a procedure not known to only borrow it.

Not seen, on purpose, to avoid false alarms: a variable freed or set under an `if` that tests it (or tests the error
it came with) or under an `if` in a `defer`, one allocated and freed under two different conditions, one used in a `switch` that covers an enum
without a default, exits under `if x == nil` or an error check, procedures that assign `context` or call `free_all`,
procedures that a caller in the same package may run with another `context.allocator`, and `main`. Also not seen: allocations kept in fields or elements, and elements of an allocated slice.
*/
package odin_lint

import "core:odin/ast"
import "core:odin/tokenizer"
import "core:slice"
import "core:strings"

// A branch of an `if` or a clause of a `switch`.
@(private = "file")
Region :: struct {
	start, end: int,
	names:      []string, // that the condition mentions
	nils:       []string, // that the condition compares with nil
	complete:   bool, // a clause of a switch that may cover every case without a default
}

@(private = "file")
Mention :: struct {
	name:   string,
	offset: int,
}

@(private = "file")
Allocation :: struct {
	name:    string,
	pos:     tokenizer.Pos,
	release: string, // the statement that frees it
	error:   string, // the variable for the second result, "" if none
}

// What is collected from a procedure before it runs.
@(private = "file")
Survey :: struct {
	c:           ^Check,
	regions:     [dynamic]Region,
	deferred:    [dynamic]Region, // `defer` statements
	changes:     [dynamic]Mention, // names freed or assigned
	releases:    [dynamic]Mention, // names freed
	idents:      [dynamic]Mention,
	errors:      map[int]string, // offset of a call to the second variable it fills
	operands:    map[^ast.Expr]bool, // names that are only an operand, as in `key in seen`
	results:     map[i32]bool, // named results
	allocations: map[int]Allocation,
	context_at:  int, // first assignment to `context` or `context.allocator`, or max(int)
	frees_all:   bool,
}

rule_leak :: proc(c: ^Check) {
	leak_scan_package(c)
	for p in c.procs {
		if is_inactive(c, p.lit) || p.name == "main" || p.name in inheriting {
			continue
		}
		survey := leak_survey(c, p.lit)
		if survey.frees_all {
			continue
		}
		f := Flow {
			c         = c,
			on_event  = leak_event,
			lit       = p.lit,
			own_calls = true,
			user      = &survey,
		}
		exec(&f, p.lit.body)
		emit(&f, {kind = .Exit, at = p.lit.body.end.offset - 1})
	}
}

// --- before the run ---

// Procedures of the package that may run with an allocator set by a caller: named in a procedure that assigns
// `context.allocator`, or named in one of those, and so on.
@(private = "file")
inheriting: map[string]bool

@(private = "file")
scanned: bool

@(private = "file")
Names :: struct {
	c:      ^Check,
	used:   [dynamic]string,
	swaps:  bool,
}

@(private = "file")
leak_scan_package :: proc(c: ^Check) {
	if scanned {
		return
	}
	scanned = true
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		names := (^Names)(v.data)
		#partial switch n in node.derived {
		case ^ast.Ident:
			append(&names.used, n.name)
		case ^ast.Assign_Stmt:
			for target in n.lhs {
				names.swaps ||= text_of(names.c, target) == "context.allocator"
			}
		}
		return v
	}
	uses: map[string][]string
	queue: [dynamic]string
	for &exported in c.sem.exported {
		other := load_file(c.sem, &exported) or_continue
		for p in other.procs {
			names := Names {
				c = &other,
			}
			v := ast.Visitor{visit, &names}
			ast.walk(&v, p.lit.body)
			uses[p.name] = names.used[:]
			if names.swaps {
				append(&queue, ..names.used[:])
			}
		}
	}
	for len(queue) > 0 {
		name := pop(&queue)
		if name in uses && name not_in inheriting {
			inheriting[name] = true
			append(&queue, ..uses[name])
		}
	}
}

@(private = "file")
leak_survey :: proc(c: ^Check, lit: ^ast.Proc_Lit) -> Survey {
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		leak_survey_node((^Survey)(v.data), node)
		return v
	}
	s := Survey {
		c          = c,
		context_at = max(int),
	}
	v := ast.Visitor{visit, &s}
	ast.walk(&v, lit.body)
	if lit.type.results != nil {
		for field in lit.type.results.list {
			for name in field.names {
				if place, ok := place_of(c, name); ok {
					s.results[place.entity] = true
				}
			}
		}
	}
	return s
}

@(private = "file")
leak_survey_node :: proc(s: ^Survey, node: ^ast.Node) {
	#partial switch n in node.derived {
	case ^ast.Ident:
		append(&s.idents, Mention{n.name, n.pos.offset})
	case ^ast.Defer_Stmt:
		append(&s.deferred, Region{start = n.pos.offset, end = n.end.offset})
	case ^ast.If_Stmt:
		region := Region {
			start = n.body.pos.offset,
			end   = n.end.offset,
		}
		region.names, region.nils = leak_condition(n.cond)
		append(&s.regions, region)
	case ^ast.Switch_Stmt:
		leak_survey_clauses(s, n.cond, n.body, n.cond != nil && !n.partial)
	case ^ast.Type_Switch_Stmt:
		tag, ok := n.tag.derived.(^ast.Assign_Stmt)
		expr := ok && len(tag.rhs) == 1 ? tag.rhs[0] : n.expr
		leak_survey_clauses(s, expr, n.body, !n.partial)
	case ^ast.Binary_Expr:
		if n.op.kind != .Cmp_And && n.op.kind != .Cmp_Or {
			s.operands[ast.unparen_expr(n.left)] = true
			s.operands[ast.unparen_expr(n.right)] = true
		}
	case ^ast.Assign_Stmt:
		leak_survey_assign(s, n)
	case ^ast.Value_Decl:
		if len(n.names) == 2 && len(n.values) == 1 {
			leak_survey_error(s, n.names[1], n.values[0])
		}
	case ^ast.Call_Expr:
		leak_survey_call(s, n)
	}
}

@(private = "file")
leak_survey_clauses :: proc(s: ^Survey, tag: ^ast.Expr, body: ^ast.Stmt, may_be_complete: bool) {
	block, ok := body.derived.(^ast.Block_Stmt)
	if !ok {
		return
	}
	has_default := false
	for stmt in block.stmts {
		clause := stmt.derived.(^ast.Case_Clause) or_continue
		has_default ||= len(clause.list) == 0
	}
	names, _ := leak_condition(tag)
	for stmt in block.stmts {
		clause := stmt.derived.(^ast.Case_Clause) or_continue
		append(
			&s.regions,
			Region {
				start = clause.pos.offset,
				end = clause.end.offset,
				names = names,
				complete = may_be_complete && !has_default,
			},
		)
	}
}

@(private = "file")
leak_survey_assign :: proc(s: ^Survey, n: ^ast.Assign_Stmt) {
	for target in n.lhs {
		text := text_of(s.c, target)
		if text == "context" || text == "context.allocator" {
			s.context_at = min(s.context_at, n.pos.offset)
		}
		if ident, ok := target.derived.(^ast.Ident); ok {
			append(&s.changes, Mention{ident.name, n.pos.offset})
		}
	}
	if len(n.lhs) == 2 && len(n.rhs) == 1 {
		leak_survey_error(s, n.lhs[1], n.rhs[0])
	}
}

@(private = "file")
leak_survey_error :: proc(s: ^Survey, second, value: ^ast.Expr) {
	ident, ok := second.derived.(^ast.Ident)
	if ok && ident.name != "_" {
		s.errors[ast.unparen_expr(value).pos.offset] = ident.name
	}
}

@(private = "file")
leak_survey_call :: proc(s: ^Survey, call: ^ast.Call_Expr) {
	// What a literal argument holds goes where the argument goes, which may be into a procedure that only borrows it.
	for arg in call.args {
		literal := arg.derived.(^ast.Comp_Lit) or_continue
		for elem in literal.elems {
			field, named := elem.derived.(^ast.Field_Value)
			s.operands[ast.unparen_expr(named ? field.value : elem)] = true
		}
	}
	callee, ok := callee_of(s.c, call)
	if !ok {
		return
	}
	switch callee.called {
	case "free_all":
		s.frees_all = true
	case "free", "delete", "builder_destroy":
		if len(call.args) == 0 {
			return
		}
		if name := leak_root_name(call.args[0]); name != "" {
			append(&s.changes, Mention{name, call.pos.offset})
			append(&s.releases, Mention{name, call.pos.offset})
		}
	}
}

// `x`, `x[:]`, `&x` and `x.buf` give "x".
@(private = "file")
leak_root_name :: proc(expr: ^ast.Expr) -> string {
	at := expr
	for at != nil {
		#partial switch e in at.derived {
		case ^ast.Ident:
			return e.name
		case ^ast.Paren_Expr:
			at = e.expr
		case ^ast.Slice_Expr:
			at = e.expr
		case ^ast.Selector_Expr:
			at = e.expr
		case ^ast.Unary_Expr:
			at = e.expr
		case:
			return ""
		}
	}
	return ""
}

@(private = "file")
leak_condition :: proc(cond: ^ast.Expr) -> (names, nils: []string) {
	Found :: struct {
		names, nils: [dynamic]string,
	}
	visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
		if node == nil {
			return nil
		}
		found := (^Found)(v.data)
		#partial switch n in node.derived {
		case ^ast.Ident:
			append(&found.names, n.name)
		case ^ast.Binary_Expr:
			if n.op.kind != .Cmp_Eq && n.op.kind != .Not_Eq {
				break
			}
			for side, i in ([2]^ast.Expr{n.left, n.right}) {
				other := i == 0 ? n.right : n.left
				if ident, ok := other.derived.(^ast.Ident); ok && ident.name == "nil" {
					append(&found.nils, leak_root_name(side))
				}
			}
		}
		return v
	}
	found: Found
	if cond != nil {
		v := ast.Visitor{visit, &found}
		ast.walk(&v, cond)
	}
	return found.names[:], found.nils[:]
}

@(private = "file")
leak_inside :: proc(r: Region, offset: int) -> bool {
	return r.start <= offset && offset < r.end
}

@(private = "file")
leak_in_any :: proc(regions: []Region, offset: int) -> bool {
	for r in regions {
		if leak_inside(r, offset) {
			return true
		}
	}
	return false
}

@(private = "file")
leak_conditional :: proc(s: ^Survey, offset: int) -> bool {
	return leak_in_any(s.regions[:], offset)
}

// True when which paths free the variable depends on something the flow engine cannot follow.
@(private = "file")
leak_guarded :: proc(s: ^Survey, name, error: string, at: int) -> bool {
	conditional := leak_conditional(s, at)
	for r in s.regions {
		if slice.contains(r.names, name) || (error != "" && slice.contains(r.names, error)) {
			for change in s.changes {
				if change.name == name && leak_inside(r, change.offset) {
					return true
				}
			}
		}
		if (conditional && !leak_inside(r, at)) || leak_in_any(s.deferred[:], r.start) {
			for release in s.releases {
				if release.name == name && leak_inside(r, release.offset) {
					return true
				}
			}
		}
		if r.complete {
			for ident in s.idents {
				if ident.name == name && leak_inside(r, ident.offset) {
					return true
				}
			}
		}
	}
	return false
}

// --- during the run ---

@(private = "file")
leak_event :: proc(f: ^Flow, e: Event) {
	s := (^Survey)(f.user)
	#partial switch e.kind {
	case .Read:
		// A copy. Calls, returns and views are followed where they are seen whole.
		if (e.use == .Value || e.use == .Return) && e.place.path == "" && e.node not_in s.operands {
			delete_key(&f.state.facts, e.place)
		}
	case .Call:
		leak_call(f, s, e.call)
	case .Return:
		for result in e.results {
			leak_hand_on(f, result)
		}
	case .Write:
		leak_write(f, s, e)
	case .Exit:
		leak_exit(f, s, e.at)
	}
}

@(private = "file")
leak_builtin :: proc(c: ^Check, callee: Callee) -> bool {
	return callee.pkg == "runtime" || entity(c, callee.entity).kind == .Builtin
}

@(private = "file")
leak_call :: proc(f: ^Flow, s: ^Survey, call: ^ast.Call_Expr) {
	callee, known := callee_of(f.c, call)
	if target, ok := released(f.c, call); ok {
		leak_release(f, target)
		return
	}
	first := 0
	if known {
		builtin := leak_builtin(f.c, callee)
		switch {
		case never_returns(f.c, callee):
			return
		case callee.pkg == "strings" && callee.called == "builder_destroy" && len(call.args) > 0:
			leak_release(f, call.args[0])
			return
		case builtin && leak_appends(callee.called):
			first = 1
		case leak_borrows(callee, builtin) || leak_views(callee):
			return
		}
	}
	for i in first ..< len(call.args) {
		spread := i == len(call.args) - 1 && call.ellipsis.kind == .Ellipsis
		if !spread || !leak_copies_plain(f.c, call.args[i]) {
			leak_hand_on(f, call.args[i])
		}
	}
	// `s.callback()` and `s->method()` may keep `s`.
	if selector, ok := ast.unparen_expr(call.expr).derived.(^ast.Selector_Expr); ok && first == 0 {
		if !is_package(f.c, selector.expr) {
			leak_hand_on(f, selector.expr)
		}
	}
}

// Borrows its first argument and keeps the others.
@(private = "file")
leak_appends :: proc(name: string) -> bool {
	switch name {
	case "append", "append_elem", "append_elems", "inject_at", "assign_at", "append_string":
		return true
	}
	return false
}

// Procedures that do not keep what they are given.
@(private = "file")
leak_borrows :: proc(callee: Callee, builtin: bool) -> bool {
	name := callee.called
	switch builtin ? "runtime" : callee.pkg {
	case "runtime":
		switch name {
		case "len", "cap", "copy", "clear", "reserve", "resize", "shrink", "print", "println", "printf", "assert",
		     "ensure", "min", "max", "size_of", "align_of", "type_of", "ordered_remove", "unordered_remove", "pop",
		     "pop_safe", "pop_front", "delete_key":
			return true
		}
	case "fmt":
		for prefix in ([?]string{"print", "eprint", "aprint", "tprint", "bprint", "sbprint", "caprint", "ctprint"}) {
			if strings.has_prefix(name, prefix) {
				return true
			}
		}
		return strings.has_prefix(name, "fprint") || strings.has_prefix(name, "assertf") || name == "panicf"
	case "strings":
		for prefix in ([?]string{"contains", "has_", "index", "last_index", "write_", "clone", "to_"}) {
			if strings.has_prefix(name, prefix) {
				return name != "to_string" && name != "to_reader"
			}
		}
		switch name {
		case "equal_fold", "compare", "count", "concatenate", "join", "repeat", "builder_len", "builder_reset",
		     "rune_count":
			return true
		}
	case "slice":
		switch name {
		case "contains", "linear_search", "binary_search", "sort", "sort_by", "reverse", "max", "min", "clone",
		     "concatenate", "equal":
			return true
		}
	case "strconv":
		return strings.has_prefix(name, "parse_")
	case "os":
		return name == "write_entire_file" || name == "exists"
	}
	return false
}

// Procedures whose result points into an argument: the argument goes where the result goes.
@(private = "file")
leak_views :: proc(callee: Callee) -> bool {
	switch callee.pkg {
	case "strings":
		return(
			callee.called == "to_string" ||
			strings.has_prefix(callee.called, "trim") ||
			strings.has_prefix(callee.called, "split") ||
			strings.has_prefix(callee.called, "truncate") ||
			callee.called == "fields" \
		)
	}
	return false
}

// Ends the fact of every variable whose memory `expr` can carry to where the expression goes.
@(private = "file")
leak_hand_on :: proc(f: ^Flow, expr: ^ast.Expr) {
	found: [dynamic]Place
	leak_carried(f.c, expr, &found)
	for place in found {
		delete_key(&f.state.facts, place)
	}
}

@(private = "file")
leak_carried :: proc(c: ^Check, expr: ^ast.Expr, out: ^[dynamic]Place) {
	if expr == nil {
		return
	}
	#partial switch e in expr.derived {
	case ^ast.Ident:
		if place, ok := place_of(c, expr); ok {
			append(out, place)
		}
	case ^ast.Paren_Expr:
		leak_carried(c, e.expr, out)
	case ^ast.Slice_Expr:
		leak_carried(c, e.expr, out)
	case ^ast.Deref_Expr:
		leak_carried(c, e.expr, out)
	case ^ast.Type_Cast:
		leak_carried(c, e.expr, out)
	case ^ast.Auto_Cast:
		leak_carried(c, e.expr, out)
	case ^ast.Type_Assertion:
		leak_carried(c, e.expr, out)
	case ^ast.Unary_Expr:
		if e.op.kind == .And {
			leak_carried_address(c, e.expr, out)
		}
	case ^ast.Selector_Expr:
		if !leak_is_plain(type_of(c, expr)) {
			leak_carried(c, e.expr, out)
		}
	case ^ast.Index_Expr:
		if !leak_is_plain(type_of(c, expr)) {
			leak_carried(c, e.expr, out)
		}
	case ^ast.Ellipsis:
		if !leak_copies_plain(c, e.expr) {
			leak_carried(c, e.expr, out)
		}
	case ^ast.Field_Value:
		leak_carried(c, e.value, out)
	case ^ast.Comp_Lit:
		for elem in e.elems {
			leak_carried(c, elem, out)
		}
	case ^ast.Ternary_If_Expr:
		leak_carried(c, e.x, out)
		leak_carried(c, e.y, out)
	case ^ast.Ternary_When_Expr:
		leak_carried(c, e.x, out)
		leak_carried(c, e.y, out)
	case ^ast.Or_Else_Expr:
		leak_carried(c, e.x, out)
		leak_carried(c, e.y, out)
	case ^ast.Or_Return_Expr:
		leak_carried(c, e.expr, out)
	case ^ast.Call_Expr:
		// Other calls are handled when they run.
		if callee, ok := callee_of(c, e); ok && leak_views(callee) {
			for arg in e.args {
				leak_carried(c, arg, out)
			}
		}
	}
}

// `&x`, `&x.field` and `&x[i]` all point into x.
@(private = "file")
leak_carried_address :: proc(c: ^Check, expr: ^ast.Expr, out: ^[dynamic]Place) {
	#partial switch e in expr.derived {
	case ^ast.Selector_Expr:
		leak_carried_address(c, e.expr, out)
	case ^ast.Index_Expr:
		leak_carried_address(c, e.expr, out)
	case:
		leak_carried(c, expr, out)
	}
}

// `..xs` copies the elements, so plain ones leave nothing behind that points into xs.
@(private = "file")
leak_copies_plain :: proc(c: ^Check, spread: ^ast.Expr) -> bool {
	source := spread
	if ellipsis, ok := source.derived.(^ast.Ellipsis); ok {
		source = ellipsis.expr
	}
	if sliced, ok := source.derived.(^ast.Slice_Expr); ok {
		source = sliced.expr
	}
	return leak_is_plain(element_type(type_of(c, source)))
}

// A type that holds no pointer, as far as its name says.
@(private = "file")
leak_is_plain :: proc(type: string) -> bool {
	switch type {
	case "int", "uint", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f16", "f32", "f64", "bool", "byte",
	     "rune", "uintptr":
		return true
	}
	return false
}

// `delete(x)`, `delete(x[:])`, `builder_destroy(&x)` and `delete(sb.buf)` free x. `delete(x[i])` and `delete(p.buf)` through a pointer do not.
@(private = "file")
leak_release :: proc(f: ^Flow, target: ^ast.Expr) {
	at := target
	for at != nil {
		#partial switch e in at.derived {
		case ^ast.Paren_Expr:
			at = e.expr
		case ^ast.Slice_Expr:
			at = e.expr
		case ^ast.Unary_Expr:
			at = e.expr
		case ^ast.Type_Cast:
			at = e.expr
		case ^ast.Selector_Expr:
			if is_pointer(type_of(f.c, e.expr)) {
				return
			}
			at = e.expr
		case:
			if place, ok := place_of(f.c, at); ok {
				delete_key(&f.state.facts, place)
			}
			return
		}
	}
}

@(private = "file")
leak_write :: proc(f: ^Flow, s: ^Survey, e: Event) {
	if e.ranged {
		return
	}
	carried: [dynamic]Place
	leak_carried(f.c, e.rhs, &carried)
	// `x = x[1:]` keeps the memory in x.
	if e.has_place && slice.contains(carried[:], e.place) {
		if e.had_old {
			f.state.facts[e.place] = e.old_fact
		}
		return
	}
	for place in carried {
		delete_key(&f.state.facts, place)
	}
	if index, ok := e.node.derived.(^ast.Index_Expr); ok {
		leak_hand_on(f, index.index) // `m[key] = v` keeps the key
	}
	if !e.has_place || e.place.path != "" {
		return
	}
	if e.had_old {
		leak_overwritten(f, s, e)
	}
	leak_allocated(f, s, e)
}

@(private = "file")
leak_overwritten :: proc(f: ^Flow, s: ^Survey, e: Event) {
	old := s.allocations[e.old_fact.at]
	// A declaration run again by a loop: the exit reports it.
	if old.pos.line == e.node.pos.line {
		return
	}
	// Two branches that each allocate look like this on the second pass of a loop.
	if e.old_fact.maybe && leak_conditional(s, e.node.pos.offset) && leak_conditional(s, e.old_fact.at) {
		return
	}
	report(
		f.c,
		e.node.pos,
		"`%s` is set here while it may still own the memory allocated on line %d, which is then lost; `%s` first",
		old.name,
		old.pos.line,
		old.release,
	)
}

@(private = "file")
leak_allocated :: proc(f: ^Flow, s: ^Survey, e: Event) {
	if e.result != 0 || e.rhs == nil || e.place.entity in s.results {
		return
	}
	value := ast.unparen_expr(e.rhs)
	if wrapped, ok := value.derived.(^ast.Or_Return_Expr); ok {
		value = ast.unparen_expr(wrapped.expr)
	}
	call, is_call := value.derived.(^ast.Call_Expr)
	if !is_call || s.context_at < call.pos.offset || entity(f.c, e.place.entity).pkg != "" {
		return
	}
	release, allocates := leak_allocator_call(f.c, call)
	if !allocates || leak_elsewhere(f.c, call) {
		return
	}
	name := text_of(f.c, e.node)
	error := s.errors[call.pos.offset]
	if leak_guarded(s, name, error, call.pos.offset) {
		return
	}
	statement := strings.concatenate({release, name, ")"})
	s.allocations[call.pos.offset] = {name, call.pos, statement, error}
	f.state.facts[e.place] = {
		kind = 1,
		at   = call.pos.offset,
	}
}

// Whether the call returns memory the caller owns, and how that memory is freed: the text before the name.
@(private = "file")
leak_allocator_call :: proc(c: ^Check, call: ^ast.Call_Expr) -> (release: string, ok: bool) {
	callee := callee_of(c, call) or_return
	name := callee.called
	switch callee.pkg {
	case "runtime", "builtin":
		switch name {
		case "new", "new_clone":
			return "free(", true
		case "make":
			// An empty slice allocates nothing.
			empty := len(call.args) == 2 && text_of(c, call.args[1]) == "0" && strings.has_prefix(text_of(c, call.args[0]), "[]")
			return "delete(", !empty
		}
	case "strings":
		switch name {
		case "builder_make", "builder_make_none", "builder_make_len", "builder_make_len_cap":
			return "strings.builder_destroy(&", true
		case "clone", "clone_to_cstring", "clone_from_bytes", "clone_from_cstring", "clone_from", "concatenate",
		     "join", "repeat", "to_upper", "to_lower", "split", "split_n", "split_lines", "fields":
			return "delete(", true
		}
	case "slice":
		return "delete(", name == "clone" || name == "clone_to_dynamic" || name == "concatenate"
	case "bytes":
		return "delete(", name == "clone"
	case "fmt":
		return "delete(", strings.has_prefix(name, "aprint") || strings.has_prefix(name, "caprint")
	case "os":
		return "delete(", name == "read_entire_file" || name == "read_entire_file_from_path"
	}
	return
}

// An allocator other than `context.allocator` is named: the memory belongs to whoever owns that.
@(private = "file")
leak_elsewhere :: proc(c: ^Check, call: ^ast.Call_Expr) -> bool {
	for arg in call.args {
		value := arg
		named := false
		if field, ok := arg.derived.(^ast.Field_Value); ok {
			value = field.value
			named = text_of(c, field.field) == "allocator"
		}
		text := text_of(c, value)
		if text == "context.allocator" {
			continue
		}
		if named || strings.contains(text, "allocator") || strings.has_suffix(type_of(c, value), "Allocator") {
			return true
		}
	}
	return false
}

@(private = "file")
leak_exit :: proc(f: ^Flow, s: ^Survey, at: int) {
	// Reports are deduplicated by position, so the order of the map only picks which exit is named.
	for _, fact in f.state.facts {
		allocation := s.allocations[fact.at]
		if leak_checked(s, allocation, at) {
			continue
		}
		report(
			f.c,
			allocation.pos,
			"`%s` is allocated here but %s freed or handed on when the procedure leaves on line %d; add `defer %s` after line %d",
			allocation.name,
			fact.maybe ? "on some path is not" : "is not",
			line_of(f.c, at),
			allocation.release,
			allocation.pos.line,
		)
	}
}

// An exit taken because the allocation failed.
@(private = "file")
leak_checked :: proc(s: ^Survey, allocation: Allocation, at: int) -> bool {
	for r in s.regions {
		if !leak_inside(r, at) || leak_inside(r, allocation.pos.offset) {
			continue
		}
		if slice.contains(r.nils, allocation.name) {
			return true
		}
		if allocation.error != "" && slice.contains(r.names, allocation.error) {
			return true
		}
	}
	return false
}
