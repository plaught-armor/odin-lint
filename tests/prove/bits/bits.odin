package bits

WORDS :: 4

Bit_Set :: struct {
	words: [WORDS]u64,
}

// requires: 0 <= at && at < 256
// ensures: result == ((s.words[at / 64] & (u64(1) << uint(at % 64))) != 0)
has :: proc(s: ^Bit_Set, at: int) -> bool {
	return s.words[at / 64] & (u64(1) << uint(at % 64)) != 0
}

// requires: 0 <= at && at < 256
// ensures: s.words[at / 64] & (u64(1) << uint(at % 64)) != 0
// ensures: forall w in 0..<4: w != at / 64 ==> s.words[w] == old(s.words[w])
// ensures: forall n in 0..<64: n != at % 64 ==> (s.words[at / 64] & (u64(1) << uint(n)) != 0) == (old(s.words[at / 64]) & (u64(1) << uint(n)) != 0)
add :: proc(s: ^Bit_Set, at: int) {
	s.words[at / 64] |= 1 << uint(at % 64)
}

// requires: 0 <= at && at < 256
// ensures: s.words[at / 64] & (u64(1) << uint(at % 64)) == 0
// ensures: forall w in 0..<4: w != at / 64 ==> s.words[w] == old(s.words[w])
// ensures: forall n in 0..<64: n != at % 64 ==> (s.words[at / 64] & (u64(1) << uint(n)) != 0) == (old(s.words[at / 64]) & (u64(1) << uint(n)) != 0)
remove :: proc(s: ^Bit_Set, at: int) {
	s.words[at / 64] &~= 1 << uint(at % 64)
}

// requires: 0 <= a && a < 256 && 0 <= b && b < 256 && a != b
use :: proc(s: ^Bit_Set, a, b: int) {
	add(s, a)
	remove(s, b)
	assert(!has(s, b))
	assert(has(s, a))
}

// ensures: result == (word >> at & 1 != 0)
read :: proc(word: u32, at: u32) -> bool {
	return word & (1 << at) != 0
}

FLAG_A :: 1
FLAG_B :: 4

// ensures: result & FLAG_B != 0
// ensures: result & FLAG_A == flags & FLAG_A
mark :: proc(flags: u8) -> u8 {
	return flags | FLAG_B
}
