package freed

Node :: struct {
	next: ^Node,
	buf:  []u8,
}

use :: proc(p: ^int) {}
refill :: proc(n: ^Node) {}
fail :: proc() -> bool {return false}

used_after :: proc() {
	p := new(int)
	free(p)
	p^ = 1 // want
}

passed_after :: proc() {
	p := new(int)
	free(p)
	use(p) // want
}

twice :: proc() {
	p := new(int)
	free(p)
	free(p) // want
}

through_a_copy :: proc() {
	p := new(int)
	q := p
	free(p)
	q^ = 1 // want
}

on_one_path :: proc(done: bool) {
	p := new(int)
	if done {
		free(p)
	}
	p^ = 1 // want
}

around_the_loop :: proc() {
	p := new(int)
	for _ in 0 ..< 3 {
		p^ = 1 // want
		free(p) // want
	}
}

by_defer_too :: proc() {
	p := new(int)
	defer free(p) // want
	free(p)
}

returned_after_defer :: proc() -> ^int {
	p := new(int)
	defer free(p)
	return p // want
}

freed_before_early_return :: proc() -> bool {
	p := new(int)
	defer free(p) // want
	if fail() {
		free(p)
		return false
	}
	return true
}

in_a_field :: proc(n: ^Node) {
	delete(n.buf)
	n.buf[0] = 1 // want
}

appended_after :: proc() {
	list: [dynamic]int
	delete(list)
	append(&list, 1) // want
}

next_of_freed :: proc(first: ^Node) {
	n := first
	for n != nil {
		free(n)
		n = n.next // want
	}
}

in_a_switch :: proc(x: int) {
	p := new(int)
	switch x {
	case 1:
		free(p)
	case 2:
		p^ = 2
	}
	p^ = 3 // want
}

// --- nothing below is wrong ---

ok_deferred :: proc() -> int {
	p := new(int)
	defer free(p)
	p^ = 1
	return p^
}

ok_set_again :: proc() {
	p := new(int)
	free(p)
	p = new(int)
	p^ = 1
	free(p)
	p = nil
	if p == nil {
		return
	}
}

ok_early_return :: proc() {
	p := new(int)
	if fail() {
		free(p)
		return
	}
	p^ = 1
	free(p)
}

ok_list :: proc(first: ^Node) {
	n := first
	for n != nil {
		next := n.next
		free(n)
		n = next
	}
}

ok_each_time_round :: proc() {
	for _ in 0 ..< 3 {
		p := new(int)
		defer free(p)
		p^ = 1
	}
}

ok_break :: proc() {
	p := new(int)
	for {
		if fail() {
			free(p)
			break
		}
		p^ = 1
	}
}

ok_refilled :: proc(n: ^Node) {
	delete(n.buf)
	refill(n)
	n.buf[0] = 1
}

ok_other_variable :: proc() {
	p, q := new(int), new(int)
	free(p)
	q^ = 1
	free(q)
}

ok_switch :: proc(x: int) {
	p := new(int)
	switch x {
	case 1:
		p^ = 1
	case:
		p^ = 2
	}
	free(p)
}

ok_silenced :: proc() {
	p := new(int)
	free(p)
	// lint:ignore freed: shows that a reasoned ignore works
	p^ = 1
}

Problem :: enum {
	None,
	Bad,
}

ok_freed_on_error :: proc() -> (res: ^int, err: Problem) {
	p := new(int)
	defer if err != nil {
		free(p)
	}
	problem() or_return
	return p, nil
}

ok_freed_unless_done :: proc() -> (res: ^int, ok: bool) {
	p := new(int)
	defer if !ok {
		free(p)
	}
	return p, true
}

bad_freed_on_success :: proc() -> (res: ^int, err: Problem) {
	p := new(int)
	defer if err == .None {
		free(p)
	}
	return p, .None // want
}

bad_freed_on_failure :: proc() -> (res: ^int, err: Problem) {
	p := new(int)
	defer if err != nil {
		free(p) // want
	}
	free(p)
	problem() or_return
	return nil, nil
}

problem :: proc() -> Problem {
	return .Bad
}

Pair :: struct {
	buf:    []int,
	buffer: []int,
}

bad_longer_name :: proc(p: ^Pair, fresh: []int) {
	delete(p.buffer)
	p.buf = fresh
	p.buffer[0] = 1 // want
}

// `or_return` runs the deferred free only on the way out.
ok_after_or_return :: proc() -> (n: int, ok: bool) {
	p := new(int)
	defer free(p)
	n = may_fail() or_return
	p^ = n
	return p^, true
}

may_fail :: proc() -> (n: int, ok: bool) {
	return 1, true
}
