package leak

import "core:fmt"
import "core:os"
import "core:slice"
import "core:strings"

Node :: struct {
	next: ^Node,
	buf:  []u8,
	n:    int,
}

Kind :: enum {
	A,
	B,
}

kept: []u8

keep :: proc(p: ^int) {}
keep_bytes :: proc(b: []u8) {}
fail :: proc() -> bool {return false}
try :: proc() -> (ok: bool) {return false}

never_freed :: proc() {
	p := new(int) // want
	p^ = 1
}

early_return :: proc() {
	b := make([]u8, 4) // want
	if fail() {
		return
	}
	delete(b)
}

one_branch_only :: proc(done: bool) {
	p := new(int) // want
	if done {
		free(p)
	}
}

lost_on_or_return :: proc() -> (ok: bool) {
	b := make([dynamic]int) // want
	try() or_return
	delete(b)
	return true
}

only_printed :: proc(a: string) {
	s := strings.clone(a) // want
	fmt.println(s, len(s))
}

formatted :: proc(n: int) -> int {
	s := fmt.aprintf("%d", n) // want
	return len(s)
}

overwritten :: proc(a: string) {
	s := strings.clone(a)
	s = strings.clone(a) // want
	delete(s)
}

set_to_nil :: proc() {
	p := new(int)
	p = nil // want
}

grown_in_a_loop :: proc(parts: []string) {
	s := strings.clone("")
	for part in parts {
		s = strings.concatenate({s, part}) // want
	}
	delete(s)
}

lookup_only :: proc(k: int) -> bool {
	seen := make(map[int]bool) // want
	seen[1] = true
	return k in seen
}

appended_to :: proc() -> int {
	list: [dynamic]int
	other := make([dynamic]int) // want
	append(&other, 1)
	append(&list, ..other[:])
	delete(list)
	return 0
}

builder_kept :: proc() {
	sb := strings.builder_make() // want
	strings.write_string(&sb, "a")
	fmt.println(strings.to_string(sb))
}

file_read :: proc(path: string) -> int {
	data, err := os.read_entire_file(path, context.allocator) // want
	if err != nil {
		return 0
	}
	return len(data)
}

wrong_length :: proc(a: string) -> bool {
	parts := strings.split(a, ",") // want
	if len(parts) != 2 {
		return false
	}
	delete(parts)
	return true
}

elements_only :: proc(a: []int) {
	c := slice.clone(a) // want
	for i in 0 ..< len(c) {
		c[i] += 1
	}
}

lost_in_a_loop :: proc() {
	for _ in 0 ..< 3 {
		p := new(int) // want
		p^ = 1
	}
}

named_context_allocator :: proc() {
	b := make([]u8, 4, context.allocator) // want
	b[0] = 1
}

// --- correct ---

deferred :: proc() {
	p := new(int)
	defer free(p)
	if fail() {
		return
	}
	p^ = 1
}

deferred_past_or_return :: proc() -> (ok: bool) {
	b := make([]u8, 4)
	defer delete(b)
	try() or_return
	return true
}

freed_on_both :: proc() {
	p := new(int)
	if fail() {
		free(p)
		return
	}
	free(p)
}

nil_checked :: proc() {
	p := new(int)
	if p != nil {
		free(p)
	}
}

returned :: proc() -> ^int {
	p := new(int)
	return p
}

returned_slice :: proc() -> []u8 {
	b := make([]u8, 4)
	return b[:2]
}

named_result :: proc() -> (out: []u8) {
	out = make([]u8, 4)
	return
}

stored :: proc(n: ^Node) {
	b := make([]u8, 4)
	n.buf = b
	p := new(Node)
	n.next = p
	g := make([]u8, 4)
	kept = g
}

passed_on :: proc() {
	p := new(int)
	keep(p)
	b := make([]u8, 4)
	keep_bytes(b[:])
}

in_a_literal :: proc(list: ^[dynamic]Node) {
	b := make([]u8, 4)
	append(list, Node{buf = b})
	p := new(Node)
	append(list, p^)
}

address_taken :: proc(out: ^^[dynamic]int) {
	list := make([dynamic]int)
	out^ = &list
}

copied :: proc() {
	p := new(int)
	q := p
	free(q)
}

temporary :: proc(a: string) {
	s := strings.clone(a, context.temp_allocator)
	b := make([]u8, 4, context.temp_allocator)
	t := fmt.aprintf("%s", s, allocator = context.temp_allocator)
	fmt.println(s, b, t)
}

own_arena :: proc(allocator := context.allocator) {
	context.allocator = context.temp_allocator
	p := new(int)
	p^ = 1
}

main :: proc() {
	p := new(int)
	p^ = 1
}

give_up :: proc() -> ! {
	os.exit(2)
}

never_comes_back :: proc() {
	p := new(int)
	if fail() {
		os.exit(1)
	}
	if fail() {
		panic("no")
	}
	if fail() {
		give_up()
	}
	free(p)
}

builder_destroyed :: proc() {
	sb := strings.builder_make()
	defer strings.builder_destroy(&sb)
	strings.write_string(&sb, "a")
}

builder_handed_back :: proc() -> string {
	sb := strings.builder_make()
	fmt.sbprintf(&sb, "%d", 1)
	return strings.to_string(sb)
}

failed_read :: proc(path: string) {
	data, err := os.read_entire_file(path, context.allocator)
	if err != nil {
		return
	}
	delete(data)
}

freed_when_read :: proc(path: string) {
	data, err := os.read_entire_file(path, context.allocator)
	if err == nil {
		delete(data)
	}
}

same_condition :: proc(wanted: bool) {
	b: []u8
	if wanted {
		b = make([]u8, 4)
	}
	if wanted {
		delete(b)
	}
}

every_case :: proc(kind: Kind) {
	p := new(int)
	switch kind {
	case .A:
		free(p)
	case .B:
		free(p)
	}
}

lazy_in_a_loop :: proc() {
	b: []u8
	for _ in 0 ..< 3 {
		if b == nil {
			b = make([]u8, 4)
		}
	}
	delete(b)
}

freed_each_pass :: proc() {
	for _ in 0 ..< 3 {
		p := new(int)
		defer free(p)
		p^ = 1
	}
}

resliced :: proc() -> []u8 {
	b := make([]u8, 4)
	b = b[1:]
	return b
}

split_keeps_source :: proc(a: string) -> []string {
	s := strings.clone(a)
	parts := strings.split(s, ",")
	return parts
}

empty_slice :: proc() {
	b := make([]u8, 0)
	fmt.println(b)
}

measured_then_lost :: proc(a: string) -> int {
	s := strings.clone(a) // want
	n := len(s)
	return n
}

literal_borrowed :: proc(a: string) {
	x := strings.clone(a)
	y := strings.concatenate({x, a})
	delete(y)
	delete(x)
}

freed_unless_done :: proc() -> (out: []u8, ok: bool) {
	b := make([]u8, 4)
	defer if !ok {
		delete(b)
	}
	if fail() {
		return
	}
	return b, true
}

runs_with_scratch :: proc() -> int {
	context.allocator = context.temp_allocator
	return inherits_scratch()
}

inherits_scratch :: proc() -> int {
	b := make([]u8, 4)
	return len(b) + inherits_deeper()
}

inherits_deeper :: proc() -> int {
	b := make([]u8, 4)
	return len(b)
}
