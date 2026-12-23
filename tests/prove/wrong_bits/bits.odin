// Mistakes with single bits. Each `want` marks a line that the prover has to report.
package wrong_bits

Bit_Set :: struct {
	words: [4]u64,
}

// The word is right, but the bit is one too far.
// requires: 0 <= at && at < 255
// ensures: s.words[at / 64] & (u64(1) << uint(at % 64)) != 0
add_next :: proc(s: ^Bit_Set, at: int) {
	s.words[at / 64] |= 1 << uint(at % 64 + 1)
} // want

// Clears the rest of the word as well.
// requires: 0 <= at && at < 256
// ensures: s.words[at / 64] & (u64(1) << uint(at % 64)) != 0
// ensures: forall n in 0..<64: old(s.words[at / 64]) & (u64(1) << uint(n)) != 0 ==> s.words[at / 64] & (u64(1) << uint(n)) != 0
add_alone :: proc(s: ^Bit_Set, at: int) {
	s.words[at / 64] = 1 << uint(at % 64)
} // want

// A shift of 32 or more leaves nothing in the word.
// ensures: result == 1
top_bit :: proc(at: u32) -> u32 {
	word: u32 = 1 << at
	return word >> at // want
}

// Flips the bit, which clears it if it was set.
// ensures: result & (u32(1) << at) != 0
// requires: at < 32
flip :: proc(word: u32, at: u32) -> u32 {
	return word ~ (1 << at) // want
}

FLAG_A :: 1
FLAG_B :: 4

// ensures: result & FLAG_A == flags & FLAG_A
clear_b :: proc(flags: u8) -> u8 {
	return flags & ~u8(FLAG_A | FLAG_B) // want
}
