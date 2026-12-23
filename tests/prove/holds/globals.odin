package holds

// Globals whose address is taken, and writes to some elements of a vector.

Tally :: struct {
	hits: int,
	at:   [3]int,
}

row_of_all := [4]int{1, 2, 3, 4}
row_beside := [4]int{1, 2, 3, 4}
tally: Tally
plain: int

// ensures: 0 <= result && result <= 4
first_over :: proc(limit: int) -> int {
	row := row_of_all[:]
	for v, i in row {
		if v > limit {
			return i
		}
	}
	return len(row)
}

// prove
sees_the_write :: proc() {
	row := row_of_all[:]
	row_of_all[1] = 7
	assert(row[1] == 7)
	row[1] = 8
	assert(row_of_all[1] == 8)
}

// ensures: row_beside[0] == old(row_beside[0]) && plain == old(plain)
other_global_stays :: proc() {
	row := row_of_all[:]
	other := row_beside[1:]
	row[0] = 5
	other[0] = 6
}

// ensures: tally.hits == 3 && tally.at == old(tally.at)
hit_tally :: proc() {
	t := &tally
	t.hits = 3
}

// prove
after_the_call :: proc() {
	tally.at[2] = 9
	row_of_all[0] = 4
	hit_tally()
	assert(tally.hits == 3 && tally.at[2] == 9 && row_of_all[0] == 4)
}

// prove
new_is_no_global :: proc() {
	t := new(Tally)
	t.hits = 1
	tally.hits = 2
	assert(t.hits == 1)
}

// prove
in_a_loop :: proc(n: int) {
	row := row_of_all[:]
	row_beside[2] = 3
	// invariant: row_beside[2] == 3
	for i in 0 ..< n {
		row[0] = i
	}
	assert(row_beside[2] == 3)
}

// ensures: t.at == {by, old(t.at[1]), by} && t.hits == old(t.hits)
outer_ones :: proc(t: ^Tally, by: int) {
	t.at.xz = {by, by}
}

// prove
swizzles :: proc() {
	v := [3]int{1, 2, 3}
	v.xz += {1, 2}
	assert(v == {2, 2, 5})
	v.zx = v.xz
	assert(v == {5, 2, 2})
	v.zyx = v
	assert(v == {2, 2, 5})
	v.xx = {10, 20} // the last one stays
	assert(v == {20, 2, 5})
	v.xy, v.yz = v.yz, v.xy
	assert(v == {2, 20, 2})
	v.rb = 4
	assert(v.xz == {4, 4})
}
