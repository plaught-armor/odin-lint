package wrong

// Globals whose address is taken, and writes to some elements of a vector.

Tally :: struct {
	hits: int,
	at:   [3]int,
}

row_of_all := [4]int{1, 2, 3, 4}
tally: Tally

// prove
may_be_the_global :: proc(row: []int, t: ^Tally) {
	if len(row) != 4 {
		return
	}
	of_all := row_of_all[:]
	of_all[1] = 7
	row[1] = 8
	assert(row_of_all[1] == 7) // want
	tally.hits = 1
	t.hits = 2
	assert(tally.hits == 1) // want
}

// prove
values_may_have_changed :: proc() {
	row := row_of_all[:] // a leading `assert` would be a requirement
	assert(row[0] == 1) // want
}

hit_tally :: proc() {
	t := &tally
	t.hits = 3
}

hit_row :: proc(i: int) {
	if i >= 0 && i < 4 {
		row_of_all[i] = 5
	}
}

// ensures: tally.hits == old(tally.hits)
by_call :: proc() {
	hit_tally()
} // want

// ensures: tally.hits == old(tally.hits)
by_call_in_a_loop :: proc(n: int) {
	for _ in 0 ..< n {
		hit_tally()
	}
} // want

// prove
row_by_call :: proc(i: int) {
	row := row_of_all[:]
	row[2] = 1
	for _ in 0 ..< i {
		hit_row(i)
	}
	assert(row[2] == 1) // want
}

// ensures: t.at[2] == old(t.at[2])
swizzle_writes :: proc(t: ^Tally) {
	t.at.xz = {1, 2}
} // want

// ensures: t.at == old(t.at)
swizzle_in_a_loop :: proc(t: ^Tally, n: int) {
	for i in 0 ..< n {
		t.at.xy += {i, i} // want
	}
} // want

// prove
swizzle_order :: proc() {
	v := [3]int{1, 2, 3}
	v.xx = {10, 20}
	assert(v.x == 10) // want
}
