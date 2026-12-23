package wrong

// invariant: 0 <= n && n <= len(at)
Chain :: struct {
	at: [8]int,
	n:  int,
}

Yard :: struct {
	chains: [2]Chain,
	more:   []Chain,
}

// prove
one_more :: proc(c: ^Chain) {
	c.n += 1
} // want

// prove
does_nothing :: proc(c: ^Chain) {
}

// prove
breaks_before_call :: proc(c: ^Chain) {
	c.n = 9
	does_nothing(c) // want
	c.n = 0
}

// prove
breaks_a_copy :: proc() -> Chain {
	return {n = -1} // want
}

// prove
breaks_one_of_many :: proc(all: []Chain, i: int) {
	if 0 <= i && i < len(all) {
		all[i].n = 12
	}
} // want

// prove
breaks_in_yard :: proc(y: ^Yard) {
	y.chains[1].n = -3
} // want

// prove
breaks_far_in_yard :: proc(y: Yard) {
	if len(y.more) > 0 {
		y.more[0].n = -3
	}
} // want

// prove
beyond_the_last :: proc(c: Chain) -> int {
	return c.at[c.n] // want
}

// makes: c
begin :: proc(c: ^Chain) {
	c.at[0] = 1
} // want

// prove
uses_too_early :: proc() {
	c := Chain{n = 20}
	does_nothing(&c) // want
}

// prove
breaks_in_loop :: proc(c: ^Chain, times: int) {
	for _ in 0 ..< times {
		c.n = min(c.n + 1, 9) // want
	}
} // want
