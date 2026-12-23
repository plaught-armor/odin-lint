package wrong

import "base:intrinsics"

// ensures: true
no_bit_set :: proc(x: u64, seen: ^[64]bool) {
	seen[intrinsics.count_trailing_zeros(x)] = true // want
}

// ensures: result < 32
ones_of_all :: proc(x: u32) -> u32 {
	return intrinsics.count_ones(x) // want
}

// ensures: x < 256 ==> result <= 7
width_short :: proc(x: u32) -> int {
	return 32 - int(intrinsics.count_leading_zeros(x)) // want
}

Counter :: struct {
	hits: u32,
}

// ensures: s.hits == old(s.hits)
atomic_adds :: proc(s: ^Counter) {
	intrinsics.atomic_add(&s.hits, 1)
} // want

// ensures: result == 1
atomic_exchanges :: proc(s: ^Counter) -> u32 {
	intrinsics.atomic_store(&s.hits, 1)
	for _ in 0 ..< 3 {
		intrinsics.atomic_exchange(&s.hits, 2)
	}
	return intrinsics.atomic_load(&s.hits) // want
}

// ensures: true
atomic_nil :: proc(s: ^Counter) -> u32 {
	return intrinsics.atomic_load(&no_counter(s).hits) // want
}

no_counter :: proc(s: ^Counter) -> ^Counter {
	return intrinsics.atomic_load(&s.hits) > 3 ? s : nil
}

// ensures: true
loads_past_end :: proc(p: []u8) -> u32 {
	if len(p) < 3 {
		return 0
	}
	return u32(intrinsics.unaligned_load((^u32le)(&p[0]))) // want
}

// ensures: true
stores_past_end :: proc(p: ^[16]u8, at: int) {
	if at >= 0 && at <= 9 {
		intrinsics.unaligned_store((^u64)(&p[at]), 7) // want
	}
}

// ensures: p[2] == old(p[2])
stores_over :: proc(p: []u8) {
	if len(p) > 8 {
		intrinsics.unaligned_store((^u16)(&p[1]), 7)
	}
} // want

// ensures: result == a + b
saturates :: proc(a, b: u8) -> u8 {
	return intrinsics.saturating_add(a, b) // want
}

// ensures: true
overflows_unseen :: proc(a, b: i32) -> i32 {
	sum, over := intrinsics.overflow_add(a, b)
	assert(sum >= a || b < 0) // want
	return over ? 0 : sum
}

// requires: n > 0
// ensures: true
makes_unchecked :: proc(n: int) -> int {
	xs, _ := make([]int, n, context.temp_allocator)
	return xs[0] // want
}

// ensures: true
appends_unchecked :: proc(xs: ^[dynamic]int) -> int {
	_, err := append(xs, 4)
	if err == nil {
		return 0
	}
	return xs[0] // want
}
