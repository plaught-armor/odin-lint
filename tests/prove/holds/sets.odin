package holds

// Bit sets and matrices.

Material :: enum {
	Wood,
	Stone,
	Iron,
	Gold,
}

Materials :: bit_set[Material]
METALS :: Materials{.Iron, .Gold}
Digits :: bit_set['0'..='9'; u64]
Small :: bit_set[0..=9; u16]

// ensures: result == (kind == .Iron || kind == .Gold)
is_metal :: proc(kind: Material) -> bool {
	return kind in METALS
}

// ensures: METALS <= result && .Wood in result
// ensures: result - {.Wood} == have + METALS - {.Wood}
add_metals :: proc(have: Materials) -> Materials {
	have := have
	have += METALS
	have |= {.Wood}
	return have
}

// ensures: result & METALS == {}
// ensures: result <= have
// ensures: card(result) <= 2
without_metals :: proc(have: Materials) -> Materials {
	return have & ~METALS
}

// ensures: result == (.Wood in have)
toggled :: proc(have: Materials) -> bool {
	turned := have ~ {.Wood}
	assert(turned != have)
	return .Wood not_in turned
}

// ensures: 0 <= result && result <= 4
count_kinds :: proc(have: Materials) -> int {
	count := 0
	// invariant: 0 <= count && count <= int(kind)
	for kind in have {
		assert(kind in have)
		count += 1
	}
	return count
}

// prove
table_of_kinds :: proc(have: Materials, counts: ^[4]int) {
	for kind in have {
		counts[int(kind)] = 1
	}
}

// ensures: result == card(have)
size_of_set :: proc(have: Materials) -> int {
	return card(have)
}

// ensures: result ==> letter >= '0' && letter <= '9'
is_digit :: proc(letter: rune) -> bool {
	return letter in Digits{'0', '1', '2', '3', '4', '5', '6', '7', '8', '9'}
}

// requires: 0 <= n && n < 10
// ensures: n in result
put :: proc(seen: Small, n: int) -> Small {
	seen := seen
	seen += {n}
	return seen
}

// A set of 16 bits, so a byte cannot be taken for another number.
// ensures: result ==> n < 10
has_byte :: proc(seen: Small, n: u8) -> bool {
	return int(n) in seen
}

Bag :: struct {
	kinds: Materials,
	flags: [3]Small,
}

// ensures: .Gold in bag.kinds
// ensures: 3 in bag.flags[1]
// ensures: bag.flags[0] == old(bag.flags[0])
fill_bag :: proc(bag: ^Bag) {
	bag.kinds += {.Gold}
	bag.flags[1] = {3}
}

Mat :: matrix[2, 3]f32

// ensures: result == 5
matrix_parts :: proc() -> f32 {
	m := Mat{
		1, 2, 3,
		4, 5, 6,
	}
	m[0, 2] = 9
	return m[1, 1]
}

// requires: 0 <= row && row < 2
// ensures: m[row, 0] == 0
clear_row :: proc(m: ^Mat, row: int) {
	for column in 0 ..< 3 {
		m[row, column] = 0
	}
	m[row, 0] = 0
}

// prove
transform :: proc(m: matrix[4, 4]f32, v: [3]f32) -> [3]f32 {
	n := m * m
	n *= 2
	moved := n * [4]f32{v.x, v.y, v.z, 1}
	return moved.xyz
}

// ensures: result.x == v.z && result.y == v.x
swizzle :: proc(v: [3]int) -> [2]int {
	return v.zx
}

// ensures: result == (a && b != 0 && 10 / b == 1 || c)
in_place :: proc(a, c: bool, b: int) -> bool {
	ok := a
	ok &&= b != 0 && 10 / b == 1
	ok ||= c
	return ok
}

// ensures: result <= x || x != x
lowest :: proc(x: f32) -> f32 {
	low := max(f32)
	assert(min(f32) == -low)
	return x < low ? x : low
}

// prove
turn :: proc(q, r: quaternion128) -> f32 {
	s := q * r
	return s.w
}

// A literal begins with the name of its type, which is something to loop over as well.
// ensures: 0 <= result && result <= 10
loop_over_literal :: proc() -> (count: int) {
	// invariant: 0 <= count && count <= x
	for x in (Small{2, 5}) {
		assert(x == 2 || x == 5)
		count += 1
	}
	return
}
