package odin_lint

import "core:fmt"
import "core:odin/ast"
import "core:odin/parser"
import "core:odin/tokenizer"
import "core:strings"

/*
Contracts: comments that start with `requires:`, `ensures:` or `invariant:` and go on with a condition in Odin. Besides
Odin's own expressions they can say

	a ==> b                          if a holds then b holds
	forall i in 0..<n: E             E holds for each i, `forall i, j in` for two of them
	exists i in 0..<n: E             E holds for some i
	old(E)                           E as it was when the procedure started
	fresh(p)                         p was made by the procedure
	result, result0, result1         the results, if they have no names

`==>` binds weaker than `||`, and a quantifier takes all that follows it.
*/

Spec_Kind :: enum {
	Expr,
	Forall,
	Exists,
	Implies,
	And,
	Or,
}

Spec :: struct {
	kind:      Spec_Kind,
	expr:      ^ast.Expr,
	a, b:      ^Spec, // of a quantifier `a` is what it says
	names:     []string,
	low, high: ^ast.Expr,
	closed:    bool, // `..=`
	text:      string,
}

Clause :: struct {
	spec: ^Spec,
	text: string,
	pos:  tokenizer.Pos,
	c:    ^Check, // whose names it uses, nil for those of the procedure
	of:   string, // the struct whose invariant it is
}

// Reads the comments above a procedure.
read_contract :: proc(all: ^Prove, info: ^PProc) {
	requires, ensures: [dynamic]Clause
	makes: [dynamic]string
	lines: [dynamic]int
	src := strings.split_lines(info.c.file.src)
	for line := info.lit.pos.line - 1; line > 0; line -= 1 {
		if _, is_comment := all.comments[{info.c, line}]; is_comment {
			append(&lines, line)
		} else if !strings.has_prefix(strings.trim_space(src[line - 1]), "@") {
			break
		}
	}
	#reverse for line in lines {
		text := comment_at(all, info.c, line)
		word, colon, rest := strings.partition(text, ":")
		switch {
		case text == PROVE || word == PROVE && colon != "":
			info.marked = true
		case strings.has_prefix(text, WRAPS_MARK):
			info.wraps = true
		case word == "requires" && colon != "":
			append(&requires, clause_of(all, info, line, rest))
			info.marked = true
		case word == "ensures" && colon != "":
			append(&ensures, clause_of(all, info, line, rest))
			info.marked = true
		case word == "makes" && colon != "":
			all.used[{info.c, line}] = true
			for name in strings.split(rest, ",") {
				append(&makes, strings.trim_space(name))
			}
			info.marked = true
		}
	}
	info.makes = makes[:]
	add_struct_rules(all, info, &requires, &ensures)
	info.requires, info.ensures = requires[:], ensures[:]
	expects: [dynamic]Clause
	append(&expects, ..requires[:])
	read_leading(all, info, &expects)
	info.expects = expects[:]
}

@(private = "file")
clause_of :: proc(all: ^Prove, info: ^PProc, line: int, text: string) -> Clause {
	all.used[{info.c, line}] = true
	clause, problem := make_clause(info.c, line, text)
	if problem != nil {
		info.refused = fmt.aprintf("has a contract on line %d that cannot be read: %s", line, problem.?)
	}
	return clause
}

make_clause :: proc(c: ^Check, line: int, text: string) -> (clause: Clause, problem: Maybe(string)) {
	end := find_top(text, "//")
	clause.text = strings.trim_space(end < 0 ? text : text[:end])
	clause.pos = {file = c.file.fullpath, line = line, column = 1}
	for token in comment_tokens(c, line) {
		clause.pos = token.pos
	}
	clause.spec, problem = read_spec(clause.text)
	return
}

@(private = "file")
comment_tokens :: proc(c: ^Check, line: int) -> []tokenizer.Token {
	for group in c.file.comments {
		for token, i in group.list {
			if token.pos.line == line {
				return group.list[i:i + 1]
			}
		}
	}
	return {}
}

// The asserts that a procedure starts with are requirements too. One in which numbers may wrap around means something
// else in a contract, where they cannot.
@(private = "file")
read_leading :: proc(all: ^Prove, info: ^PProc, expects: ^[dynamic]Clause) {
	body, is_block := info.lit.body.derived.(^ast.Block_Stmt)
	if !is_block || info.wraps {
		return
	}
	for stmt in body.stmts {
		expr, is_expr := stmt.derived.(^ast.Expr_Stmt)
		if !is_expr {
			return
		}
		call, is_call := expr.expr.derived.(^ast.Call_Expr)
		if !is_call || len(call.args) == 0 {
			return
		}
		callee, known := callee_of(info.c, call)
		if !known || callee.pkg != "runtime" || callee.called != "assert" {
			return
		}
		for line in ([]int{call.pos.line, call.pos.line - 1}) {
			if strings.has_prefix(comment_at(all, info.c, line), WRAPS_MARK) {
				return
			}
		}
		text := text_of(info.c, call.args[0])
		spec := new_clone(Spec{kind = .Expr, expr = call.args[0], text = text})
		append(expects, Clause{spec = spec, text = text, pos = call.pos})
		info.leading[call] = true
	}
}

// The invariants of a loop: directly above it, or first in its body, if no other loop follows them there.
loop_clauses :: proc(p: ^Prover, stmt, body: ^ast.Stmt) -> []Clause {
	lines: [dynamic]int
	for line := stmt.pos.line - 1; line > 0; line -= 1 {
		if _, is_comment := p.all.comments[{p.c, line}]; !is_comment {
			break
		}
		append(&lines, line)
	}
	above := len(lines)
	inner := first_loop(body)
	for line := body.pos.line + 1; line < body.end.line; line += 1 {
		if line == inner {
			resize(&lines, above)
			break
		}
		if _, is_comment := p.all.comments[{p.c, line}]; !is_comment {
			break
		}
		append(&lines, line)
	}
	clauses: [dynamic]Clause
	for line in lines {
		word, colon, rest := strings.partition(comment_at(p.all, p.c, line), ":")
		if word != "invariant" || colon == "" {
			continue
		}
		p.all.used[{p.c, line}] = true
		clause, problem := make_clause(p.c, line, rest)
		if problem != nil {
			refuse_proof(p, stmt, "the invariant on line %d cannot be read: %s", line, problem.?)
		}
		append(&clauses, clause)
	}
	return clauses[:]
}

// The line of the loop that a body starts with, 0 if it starts with something else.
@(private = "file")
first_loop :: proc(body: ^ast.Stmt) -> int {
	block, is_block := body.derived.(^ast.Block_Stmt)
	if !is_block || len(block.stmts) == 0 {
		return 0
	}
	#partial switch _ in block.stmts[0].derived {
	case ^ast.For_Stmt, ^ast.Range_Stmt, ^ast.Unroll_Range_Stmt:
		return block.stmts[0].pos.line
	}
	return 0
}

// Reads a condition. Only what Odin does not have is taken apart here.
read_spec :: proc(text: string) -> (s: ^Spec, problem: Maybe(string)) {
	s = new(Spec)
	s.text = strings.trim_space(text)
	if s.text == "" {
		return s, "there is no condition"
	}
	if starts_with_word(s.text, "forall") || starts_with_word(s.text, "exists") {
		return s, read_quantifier(s)
	}
	for op, i in ([]string{"==>", "||", "&&"}) {
		if i > 0 && !is_special(s.text) {
			break
		}
		if at := find_top(s.text, op); at >= 0 {
			kinds := [3]Spec_Kind{.Implies, .Or, .And}
			s.kind = kinds[i]
			s.a = read_spec(s.text[:at]) or_return
			s.b = read_spec(s.text[at + len(op):]) or_return
			return
		}
	}
	if is_special(s.text) && s.text[0] == '(' && s.text[len(s.text) - 1] == ')' {
		return read_spec(s.text[1:len(s.text) - 1])
	}
	s.expr, problem = read_expr(s.text)
	return
}

@(private = "file")
read_quantifier :: proc(s: ^Spec) -> (problem: Maybe(string)) {
	s.kind = starts_with_word(s.text, "forall") ? .Forall : .Exists
	names, in_word, rest := strings.partition(s.text[len("forall"):], " in ")
	colon := find_top(rest, ":")
	if in_word == "" || colon < 0 {
		return "write `forall i in 0..<n: CONDITION`"
	}
	list := strings.split(names, ",")
	for &name in list {
		name = strings.trim_space(name)
		if name == "" || strings.contains_any(name, " ()") {
			return "write `forall i in 0..<n: CONDITION`"
		}
	}
	s.names = list
	range := rest[:colon]
	at := find_top(range, "..<")
	if at < 0 {
		at = find_top(range, "..=")
		s.closed = true
	}
	if at < 0 {
		return "a range is written `0..<n` or `0..=n`"
	}
	s.low = read_expr(range[:at]) or_return
	s.high = read_expr(range[at + 3:]) or_return
	s.a = read_spec(rest[colon + 1:]) or_return
	return
}

is_letter :: proc(b: byte) -> bool {
	return b == '_' || b >= '0' && b <= '9' || b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z' || b >= 0x80
}

@(private = "file")
starts_with_word :: proc(s, word: string) -> bool {
	return strings.has_prefix(s, word) && len(s) > len(word) && !is_letter(s[len(word)])
}

// True if there is something in it that Odin does not have.
@(private = "file")
is_special :: proc(s: string) -> bool {
	for i in 0 ..< len(s) {
		if strings.has_prefix(s[i:], "==>") {
			return true
		}
		if (i == 0 || !is_letter(s[i - 1])) && (starts_with_word(s[i:], "forall") || starts_with_word(s[i:], "exists")) {
			return true
		}
	}
	return false
}

// Where `op` is, outside of all parentheses and quotes and before the first quantifier. -1 if nowhere.
find_top :: proc(s, op: string) -> int {
	depth := 0
	quote: byte
	for i := 0; i < len(s); i += 1 {
		b := s[i]
		switch {
		case quote != 0:
			if b == '\\' {
				i += 1
			} else if b == quote {
				quote = 0
			}
		case b == '"' || b == '\'' || b == '`':
			quote = b
		case b == '(' || b == '[' || b == '{':
			depth += 1
		case b == ')' || b == ']' || b == '}':
			depth -= 1
		case depth == 0 && strings.has_prefix(s[i:], op):
			return i
		case depth == 0 && (i == 0 || !is_letter(s[i - 1])) && (starts_with_word(s[i:], "forall") || starts_with_word(s[i:], "exists")):
			return -1
		}
	}
	return -1
}

@(private = "file")
read_expr :: proc(text: string) -> (e: ^ast.Expr, problem: Maybe(string)) {
	silent :: proc(pos: tokenizer.Pos, format: string, args: ..any) {}
	p := parser.default_parser()
	p.err, p.warn = silent, silent
	p.file = new(ast.File)
	p.file.src = text
	p.tok.flags += {.Insert_Semicolon}
	tokenizer.init(&p.tok, text, "contract", silent)
	parser.advance_token(&p)
	e = parser.parse_expr(&p, false)
	at_end := p.curr_tok.kind == .EOF || p.curr_tok.kind == .Semicolon && p.curr_tok.pos.offset >= len(text)
	if e == nil || p.file.syntax_error_count > 0 || p.error_count > 0 || p.tok.error_count > 0 || !at_end {
		return e, fmt.aprintf("`%s` is not an expression", strings.trim_space(text))
	}
	return e, nil
}
