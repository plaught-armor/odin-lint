package wrong

// Parts of something bigger, lent to a procedure. What the procedure does to them has to be seen.

Pair :: struct {
	x, y: int,
}

Box :: struct {
	first:  Pair,
	others: [4]Pair,
	list:   [dynamic]int,
	doors:  int,
}

// ensures: p.x == 1
set_one :: proc(p: ^Pair) {
	p.x = 1
}

set_two :: proc(p: ^Pair) {
	p.x = 2
}

// Writes through a pointer that may be either.
set_some :: proc(a, b: ^Pair, first: bool) {
	p := a
	if !first {
		p = b
	}
	p.x = 3
}

// ensures: result == old(b.first.x)
forgets_write :: proc(b: ^Box) -> int {
	set_one(&b.first)
	return b.first.x // want
}

// ensures: p.x == 1
set_more :: proc(p: ^Pair) {
	p.x = 1
	p.y = 1
}

// The contract of `set_more` says nothing about `y`.
// ensures: b.first.y == old(b.first.y)
beyond_contract :: proc(b: ^Box) {
	set_more(&b.first)
} // want

// ensures: b.others[0].x == old(b.others[0].x)
// requires: 0 <= i && i < 4
other_index :: proc(b: ^Box, i: int) {
	set_two(&b.others[i])
} // want

// requires: 0 <= i && i <= 4
too_far :: proc(b: ^Box, i: int) {
	set_two(&b.others[i]) // want
}

// ensures: result == 0
in_a_loop :: proc() -> int {
	b: Box
	for _ in 0 ..< 3 {
		set_two(&b.first)
	}
	return b.first.x // want
}

// ensures: result == 0
either_in_a_loop :: proc(first: bool) -> int {
	b: Box
	for _ in 0 ..< 3 {
		set_some(&b.first, &b.others[1], first)
	}
	return b.first.x // want
}

// requires: 0 <= i && i < 4 && 0 <= j && j < 4
same_twice :: proc(b: ^Box, i, j: int) {
	set_some(&b.others[i], &b.others[j], true) // want
}

// prove
one_box_twice :: proc(b, c: ^Box) {
	set_some(&b.first, &c.first, true) // want
}

add_to :: proc(list: ^[dynamic]int) {
	append(list, 1)
}

// ensures: len(b.list) == old(len(b.list))
list_grows :: proc(b: ^Box) {
	add_to(&b.list)
} // want

// ensures: result == 0
list_grows_in_a_loop :: proc() -> int {
	b: Box
	for _ in 0 ..< 3 {
		add_to(&b.list)
	}
	return len(b.list) // want
}

first_of_all :: proc(p: ^Pair, all: []Pair) {
	all[0].x = 4
	p.x = 5
}

// ensures: b.others[0].x == 4
also_a_slice :: proc(b: ^Box) {
	first_of_all(&b.others[0], b.others[:]) // want
}

// ensures: list[0].x == 4
part_and_slice :: proc(list: []Pair) {
	set_int(&list[0].x, list) // want
}

set_int :: proc(p: ^int, all: []Pair) {
	p^ = 5
	all[0].x = 4
}
