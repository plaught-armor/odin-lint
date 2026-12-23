package wrong

// Slices of arrays inside something bigger. What is done through them has to be seen.

Rack :: struct {
	a, b:  [4]int,
	pairs: [3]Pair,
	n:     int,
}

put_first :: proc(s: []int, v: int) {
	if len(s) > 0 {
		s[0] = v
	}
}

// ensures: len(s) > 0 ==> s[0] == v
put_first_told :: proc(s: []int, v: int) {
	if len(s) > 0 {
		s[0] = v
	}
}

// ensures: r.a == old(r.a)
write_seen_inline :: proc(r: ^Rack) {
	put_first(r.a[1:], 7)
} // want

// ensures: r.a == old(r.a)
write_seen_told :: proc(r: ^Rack) {
	put_first_told(r.a[1:], 7)
} // want

// ensures: r.a[1] == old(r.a[1])
write_seen_after_call :: proc(r: ^Rack) {
	write_seen_told(r)
	assert(r.a[1] != 7) // want
}

caller_of_put :: proc(r: ^Rack) {
	put_first_told(r.a[:], 1)
}

// ensures: r.a[0] == old(r.a[0])
write_seen_two_deep :: proc(r: ^Rack) {
	caller_of_put(r)
} // want

// requires: r.a[0] == 5
// ensures: r.a[0] == 5
write_in_loop :: proc(r: ^Rack, n: int) {
	for i in 0 ..< n {
		put_first_told(r.a[:], i)
	}
} // want

// ensures: rows[0][0] == old(rows[0][0])
write_to_rows :: proc(rows: [][4]int) {
	for &row in rows {
		put_first_told(row[:], 3)
	}
} // want

// ensures: result == 0
local_rows :: proc() -> int {
	rows: [3][4]int
	for &row in rows {
		put_first_told(row[:], 3)
	}
	return rows[1][0] // want
}

// ensures: true
range_unknown :: proc(r: ^Rack) {
	put_first(r.a[:r.n], 7) // want
}

// ensures: true
loop_range_unknown :: proc(r: ^Rack) -> int {
	last := 0
	for x in r.a[:r.n] { // want
		last = x
	}
	return last
}

// ensures: r.pairs[0].x == old(r.pairs[0].x)
loop_writes :: proc(r: ^Rack) {
	for &p in r.pairs[:2] {
		p.x = 1
	}
} // want

// ensures: r.a[2] == old(r.a[2])
copy_writes :: proc(r: ^Rack) {
	copy(r.a[1:], r.b[:])
} // want

// ensures: r.a[2] == r.a[0]
copy_is_no_smear :: proc(r: ^Rack) {
	copy(r.a[1:], r.a[:3])
} // want

// ensures: result == 0
last_index :: proc(r: ^Rack) -> int {
	last := 0
	for _, i in r.a[1:3] {
		last = i
	}
	return last // want
}
