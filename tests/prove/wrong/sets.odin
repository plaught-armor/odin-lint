package wrong

Color :: enum {
	Red,
	Green,
	Blue,
}

Colors :: bit_set[Color]
Tiny :: bit_set[0..=5]

// ensures: .Red in result
drops_red :: proc(have: Colors) -> Colors {
	return have - {.Red} // want
}

// ensures: result == have
adds_one :: proc(have: Colors) -> Colors {
	return have + {.Blue} // want
}

// prove
out_of_reach :: proc(n: int) -> Tiny {
	return {n} // want
}

// prove
cut_down :: proc(have: Tiny, n: int) -> bool {
	return n in have // want
}

// ensures: result == 3
counts_all :: proc(have: Colors) -> int {
	count := 0
	for _ in have {
		count += 1
	}
	return count // want
}

// ensures: card(result) == card(have) + 1
grows :: proc(have: Colors) -> Colors {
	return have + {.Green} // want
}

// ensures: a <= b || b <= a
one_in_other :: proc(a, b: Colors) {
} // want

// prove
row_too_far :: proc(m: ^matrix[2, 3]f32, row: int) {
	m[row, 0] = 1 // want
}

// prove
column_too_far :: proc(m: matrix[2, 3]f32, column: int) -> f32 {
	return m[1, column] // want
}

// ensures: m[0, 1] == 0
wrong_corner :: proc(m: ^matrix[2, 2]f32) {
	m[1, 0] = 0
} // want

// ensures: result[0, 0] == m[0, 0]
product_is_unknown :: proc(m: matrix[2, 2]f32) -> matrix[2, 2]f32 {
	return m * m // want
}

// ensures: result.x == v.x
turned_around :: proc(v: [2]int) -> [2]int {
	return v.yx // want
}

// ensures: result == b
or_in_place :: proc(a, b: bool) -> bool {
	ok := a
	ok ||= b
	return ok // want
}

// prove
right_side_runs :: proc(a: bool, b: int) -> bool {
	ok := a
	ok &&= 10 / b == 1 // want
	return ok
}
