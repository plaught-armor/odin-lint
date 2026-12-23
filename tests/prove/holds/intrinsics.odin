package holds

import "base:intrinsics"
import "base:runtime"
import "core:math/bits"

// ensures: 0 <= result && result <= 64
ones :: proc(x: u64) -> int {
	return int(intrinsics.count_ones(x))
}

// The loop over the bits that are set, as it is written everywhere.
// requires: len(out) >= 64
// ensures: 0 <= result && result <= 64
set_bits :: proc(word: u64, seen: ^[64]bool, out: []u32) -> int {
	n := 0
	// invariant: 0 <= n && n <= 64
	for m := word; m != 0 && n < 64; m &= m - 1 {
		at := intrinsics.count_trailing_zeros(m)
		seen[at] = true
		out[n] = u32(at)
		n += 1
	}
	return n
}

// ensures: (x == 0) == (result == 32)
low_zeros :: proc(x: u32) -> u32 {
	return bits.trailing_zeros(x)
}

// The number of bits that x needs.
// ensures: 0 <= result && result <= 32
// ensures: x < 256 ==> result <= 8
// ensures: x >= 256 ==> result > 8
width :: proc(x: u32) -> int {
	return 32 - int(intrinsics.count_leading_zeros(x))
}

Shared :: struct {
	hits:  u32,
	other: int,
}

shared_total: u32

// ensures: s.other == old(s.other)
counts :: proc(s: ^Shared) -> u32 {
	intrinsics.atomic_add(&s.hits, 1)
	intrinsics.atomic_store_explicit(&shared_total, 3, .Release)
	if _, ok := intrinsics.atomic_compare_exchange_strong(&s.hits, 0, 1); ok {
		return 1
	}
	return intrinsics.atomic_load(&s.hits)
}

// ensures: s.hits == old(s.hits)
only_loads :: proc(s: ^Shared) -> u32 {
	return intrinsics.atomic_load_explicit(&s.hits, .Acquire)
}

// requires: len(p) >= 8
// ensures: p[0] == old(p[0])
stores_past_first :: proc(p: []u8, v: u32) {
	intrinsics.unaligned_store((^u32le)(&p[1]), u32le(v))
}

// ensures: true
loads_words :: proc(p: []u8) -> u64 {
	sum: u64
	words := len(p) / 8
	for k in 0 ..< words {
		sum ~= u64(intrinsics.unaligned_load((^u64le)(&p[k * 8])))
	}
	return sum
}

// ensures: result <= 255 && (a + b <= 255 ==> result == a + b)
adds_up_to :: proc(a, b: u8) -> u8 {
	return intrinsics.saturating_add(a, b)
}

// ensures: ok ==> total == a + b
adds_if_it_fits :: proc(a, b: i32) -> (total: i32, ok: bool) {
	sum, over := intrinsics.overflow_add(a, b)
	if intrinsics.unlikely(over) {
		return 0, false
	}
	return sum, true
}

// ensures: len(result) == 0 || len(result) == n
// requires: n >= 0
makes_or_not :: proc(n: int) -> []int {
	xs, err := make([]int, n)
	if err != nil {
		return nil
	}
	return xs
}

// requires: n >= 0
// ensures: err == nil ==> len(xs) == n
makes_or_returns :: proc(n: int) -> (xs: []int, err: bits_error) {
	xs = make([]int, n) or_return
	return xs, nil
}

bits_error :: runtime.Allocator_Error

// ensures: len(xs) >= old(len(xs)) && len(xs) <= old(len(xs)) + 1
adds_or_not :: proc(xs: ^[dynamic]int) -> bool {
	_, err := append(xs, 4)
	if err != nil {
		return false
	}
	assert(xs[len(xs) - 1] == 4)
	return true
}

// ensures: result == 0x3412
swaps_bytes :: proc() -> u16 {
	x: u16 = 0x1234
	return intrinsics.byte_swap(x)
}

// ensures: intrinsics.byte_swap(result) == x
swaps_back :: proc(x: i16) -> i16 {
	return intrinsics.byte_swap(x)
}

// ensures: result == 3
zeros_below :: proc() -> int {
	x := -8
	return intrinsics.count_trailing_zeros(x)
}

// ensures: sum == 4 && too_big
goes_round :: proc() -> (sum: u8, too_big: bool) {
	x: u8 = 250
	return intrinsics.overflow_add(x, 10)
}
