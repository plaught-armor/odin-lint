package holds

// Slices of arrays that are inside something bigger.

Shelf :: struct {
	cans:  [6]int,
	jars:  [6]int,
	boxes: [3]Vec,
	n:     int,
}

// requires: forall k in 0..<len(s): -1000 < s[k] && s[k] < 1000
// requires: len(s) <= 6
// ensures: -6000 <= result && result <= 6000
sum_few :: proc(s: []int) -> int {
	total := 0
	// invariant: -1000 * index <= total && total <= 1000 * index
	for x in s {
		total += x
	}
	return total
}

// ensures: forall k in 0..<len(s): s[k] == v
fill_slice :: proc(s: []int, v: int) {
	// invariant: forall k in 0..<i: s[k] == v
	for i in 0 ..< len(s) {
		s[i] = v
	}
}

// No contract, as it does something else when the two overlap.
swap_slices :: proc(a, b: []int) {
	assert(len(a) == len(b))
	// invariant: forall k in 0..<i: a[k] == old(b[k]) && b[k] == old(a[k])
	// invariant: forall k in i..<len(a): a[k] == old(a[k]) && b[k] == old(b[k])
	for i in 0 ..< len(a) {
		a[i], b[i] = b[i], a[i]
	}
}

// requires: 0 <= s.n && s.n <= 6
// requires: forall k in 0..<s.n: -1000 < s.cans[k] && s.cans[k] < 1000
// ensures: s.n == old(s.n)
sum_cans :: proc(s: ^Shelf) -> int {
	return sum_few(s.cans[:s.n])
}

// requires: 0 <= at && at <= 4
// ensures: s.cans[at] == 9 && s.cans[at + 1] == 9 && s.jars == old(s.jars) && s.n == old(s.n)
// ensures: forall k in 0..<6: k < at || k > at + 1 ==> s.cans[k] == old(s.cans[k])
fill_two :: proc(s: ^Shelf, at: int) {
	fill_slice(s.cans[at:at + 2], 9)
}

// ensures: s.cans[0] == 4 && s.cans[5] == 4
fill_all :: proc(s: ^Shelf) {
	fill_slice(s.cans[:], 4)
}

// ensures: s.jars == old(s.cans) && s.cans == old(s.jars)
swap_shelves :: proc(s: ^Shelf) {
	swap_slices(s.cans[:], s.jars[:])
}

// Reads the same array twice, which is fine as long as nothing is written.
// ensures: result == (a[0] == b[0])
same_start :: proc(a, b: []int) -> bool {
	assert(len(a) > 0 && len(b) > 0)
	return a[0] == b[0]
}

// ensures: result
same_twice :: proc(s: ^Shelf) -> bool {
	return same_start(s.cans[:3], s.cans[:])
}

// requires: 0 <= i && i < len(rows)
// ensures: rows[i][2] == 1
// ensures: forall k in 0..<len(rows): k != i ==> rows[k] == old(rows[k])
fill_row :: proc(rows: [][4]int, i: int) {
	fill_slice(rows[i][1:], 1)
}

// ensures: a[0] == old(a[0]) && a[3] == 2
fill_pointed :: proc(a: ^[4]int) {
	fill_slice(a[1:], 2)
}

// ensures: result == 3
fill_rows :: proc() -> int {
	rows: [3][4]int
	for &row in rows {
		fill_slice(row[:], 3)
	}
	fill_slice(rows[2][:], 3)
	return rows[2][3]
}

// ensures: s.cans[1] == old(s.cans[0]) && s.cans[5] == old(s.cans[4]) && s.cans[0] == old(s.cans[0])
// ensures: s.jars == old(s.jars) && s.n == old(s.n)
shift_cans :: proc(s: ^Shelf) {
	copy(s.cans[1:], s.cans[:5])
}

// requires: len(out) >= 6
// ensures: result == 6 && out[5] == s.jars[5]
copy_out :: proc(s: ^Shelf, out: []int) -> int {
	return copy(out, s.jars[:])
}

// requires: 0 <= s.n && s.n <= 6
// ensures: forall k in 0..<s.n: s.cans[k] == 0
// ensures: forall k in s.n..<6: s.cans[k] == old(s.cans[k])
// ensures: s.n == old(s.n) && s.jars == old(s.jars)
empty_used :: proc(s: ^Shelf) {
	// invariant: forall k in 0..<index: s.cans[k] == 0
	// invariant: forall k in index..<6: s.cans[k] == old(s.cans[k])
	for &can in s.cans[:s.n] {
		can = 0
	}
}

// ensures: result == s.cans[5]
last_of_part :: proc(s: ^Shelf) -> int {
	last := 0
	// invariant: index > 0 ==> last == s.cans[2 + index - 1]
	for can in s.cans[2:] {
		last = can
	}
	return last
}

// ensures: s.boxes[1].x == 0 && s.cans == old(s.cans)
clear_boxes :: proc(s: ^Shelf) {
	// invariant: forall k in 0..<index: s.boxes[k].x == 0
	for &box in s.boxes[:] {
		box.x = 0
	}
}
