// The package `tests/checked.sh` builds with checked.sh. Every case but "fits" must stop with the message after `// says:`
// on the line it is on.
package checked_cases

import "core:os"
import "scale"

NOTE :: #load("note.txt", string)
TABLE: [4]int
LAST :: len(TABLE) - 1 // a constant, and has to stay one

Point :: struct {
	x, y: i32,
}

// The product of two numbers and the sum of their bits, both meant to wrap.
// wraps: a checksum
marked :: proc(a, b: u8) -> u8 {
	return a * b + a
}

fits :: proc(n: int) {
	small := u8(250 + n)
	word := u32(0xFFFF_FF00) + u32(n)
	p := Point{-i32(n), i32(n)}

	wrapped := small + 10 // wraps: planted
	bytes := [2]u8{u8(word), u8(word >> 8)}
	sample := i16(u16(0xFFFE) + u16(n))
	mixed := u64(n) * 0x9E37_79B9_7F4A_7C15 + 0xBF58_476D_1CE4_E5B9
	cell := u64(p.x) * 73856093 ~ u64(p.y) * 19349663
	back := u32(p.x)
	half := f32(n) * 0.5 + 0.25
	v := [3]f32{1, 2, half} * 2 - 1
	assert(wrapped < small && bytes[1] == 0xFF && sample == -1 && back == max(u32) && v[0] == 1 && LAST == 3)
	assert(marked(200, small) != 0 && mixed != cell && scale.twice(3) == 6 && len(NOTE) > 0)
}

main :: proc() {
	n := len(os.args) - 1 // 1, and not known when compiling
	small, word, large, p := u8(254 + n), uint(n), i32(70_000 * n), Point{max(i32), 0}
	switch os.args[1] {
	case "fits":
		fits(n)
	case "add":
		small = small + u8(n) // says: 255 + 1 does not fit in u8
	case "sub":
		word = word - 2 // says: 1 - 2 does not fit in uint
	case "mul":
		large = large * large // says: 70000 * 70000 does not fit in i32
	case "assign":
		p.x += i32(n) // says: 2147483647 + 1 does not fit in i32
	case "nested":
		large = 2 * (large - 1) * (large + 1) // says: 139998 * 70001 does not fit in i32
	case "cast":
		small = u8(large) // says: 70000 does not fit in u8
	case "cast_negative":
		small = cast(u8)(-n) // says: -1 does not fit in u8
	case "cast_float":
		small = u8(f32(n) * 300) // says: a float does not fit in u8
	case "import":
		small = scale.twice(small)
	}
	os.exit(int(small) + int(word) + int(large) + int(p.x) == 0 ? 3 : 0)
}
