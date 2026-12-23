package holds

import "core:slice"

// Growing, packing, floats, results of errors, and procedures that use each other.

// ensures: len(list^) == old(len(list^)) + 1
// ensures: list[len(list^) - 1] == value
// ensures: forall i in 0..<old(len(list^)): list[i] == old(list[i])
push :: proc(list: ^[dynamic]int, value: int) {
	append(list, value)
}

Stack :: struct {
	items: [8]int,
	count: int,
}

// requires: 0 <= s.count && s.count < 8
// ensures: s.count == old(s.count) + 1 && s.items[s.count - 1] == x
// ensures: forall i in 0..<old(s.count): s.items[i] == old(s.items[i])
stack_push :: proc(s: ^Stack, x: int) {
	s.items[s.count] = x
	s.count += 1
}

// requires: 0 < s.count && s.count <= 8
// ensures: s.count == old(s.count) - 1 && result == old(s.items[s.count - 1])
// ensures: forall i in 0..<s.count: s.items[i] == old(s.items[i])
stack_pop :: proc(s: ^Stack) -> int {
	s.count -= 1
	return s.items[s.count]
}

// Known only from the two contracts above.
// requires: 0 <= s.count && s.count < 8
// ensures: result == x && s.count == old(s.count)
push_and_pop :: proc(s: ^Stack, x: int) -> int {
	stack_push(s, x)
	return stack_pop(s)
}

// ensures: u16(hi) * 256 + u16(lo) == result
join :: proc(hi, lo: u8) -> u16 {
	return u16(hi) << 8 | u16(lo)
}

// ensures: hi == u8(x / 256) && lo == u8(x % 256)
split :: proc(x: u16) -> (hi, lo: u8) {
	return u8(x >> 8), u8(x & 0xff)
}

// ensures: h == hi && l == lo
split_joined :: proc(hi, lo: u8) -> (h, l: u8) {
	return split(join(hi, lo))
}

Error :: enum {
	None,
	Empty,
	Too_Long,
}

// ensures: err == .None ==> 0 < n && n <= 16 && n == len(s)
// ensures: err == .Empty ==> len(s) == 0
check_length :: proc(s: []u8) -> (n: int, err: Error) {
	if len(s) == 0 {
		return 0, .Empty
	}
	if len(s) > 16 {
		return 0, .Too_Long
	}
	return len(s), .None
}

// ensures: err == .None ==> len(s) > 0 && len(s) <= 16 && result0 == s[0]
first_byte :: proc(s: []u8) -> (b: u8, err: Error) {
	n := check_length(s) or_return
	assert(n > 0)
	return s[0], .None
}

// ensures: 0 <= result && result <= 6
weight :: proc(e: Error) -> int {
	total := 0
	switch e {
	case .None:
		total += 1
		fallthrough
	case .Empty:
		total += 2
	case .Too_Long:
		total = 6
	}
	return total
}

// requires: 0 <= x && x <= 1 && 0 <= y && y <= 1
// ensures: result >= 0 && result <= 1
average :: proc(x, y: f32) -> f32 {
	return (x + y) / 2
}

// NaN is caught by the first test.
// ensures: result >= 0 && result <= 1
saturate :: proc(x: f32) -> f32 {
	if !(x > 0) {
		return 0
	}
	return min(x, 1)
}

// ensures: exists row in 0..<4: result == rows[row]
any_row :: proc(rows: [4]int, pick: u32) -> int {
	return rows[pick % 4]
}

// ensures: result ==> exists i, j in 0..<len(s): i < j && s[i] == s[j]
// ensures: !result ==> forall i, j in 0..<len(s): i < j ==> s[i] != s[j]
has_twice :: proc(s: []int) -> bool {
	// invariant: forall a in 0..<i: forall b in 0..<len(s): a < b ==> s[a] != s[b]
	outer: for i in 0 ..< len(s) {
		// invariant: i < j && forall b in i + 1..<j: s[i] != s[b]
		for j in i + 1 ..< len(s) {
			if s[i] == s[j] {
				return true
			}
		}
	}
	return false
}

// ensures: len(result) == len(s)
// ensures: forall i in 0..<len(s): result[i] == s[i]
copy_of :: proc(s: []int, allocator := context.allocator) -> []int {
	out := make([]int, len(s), allocator)
	copy(out, s)
	return out
}

// ensures: forall i in 1..<len(s): s[i - 1] <= s[i]
sort_it :: proc(s: []int) {
	// invariant: forall a, b in 0..<i: a <= b ==> s[a] <= s[b]
	for i in 0 ..< len(s) {
		// invariant: 0 <= j && j <= i
		// invariant: forall a, b in 0..=i: a <= b && b != j ==> s[a] <= s[b] || a == j
		// invariant: forall b in j + 1..=i: s[j] <= s[b]
		for j := i; j > 0 && s[j - 1] > s[j]; j -= 1 {
			s[j - 1], s[j] = s[j], s[j - 1]
		}
	}
}

BITS :: 4

// Packs four small numbers and reads one back.
// requires: forall i in 0..<4: v[i] < 16
// ensures: result == v[at]
packed :: proc(v: [4]u16, at: u32) -> u16 {
	assert(at < 4)
	word := v[0] | v[1] << BITS | v[2] << (2 * BITS) | v[3] << (3 * BITS)
	return word >> (at * BITS) & 0xf
}

// ensures: result >= 0
total_length :: proc(names: []string) -> int {
	total := 0
	// invariant: total >= 0 && total <= 100 * i
	for name, i in names {
		if len(name) > 100 || i >= 1000 {
			break
		}
		total += len(name)
	}
	return total
}

Ring :: struct {
	data:       []int,
	head, used: int,
}

// requires: len(r.data) > 0 && 0 <= r.head && r.head < len(r.data) && 0 <= r.used && r.used < len(r.data)
// ensures: 0 <= r.head && r.head < len(r.data) && r.used == old(r.used) + 1
ring_put :: proc(r: ^Ring, x: int) {
	tail := r.head + r.used
	if tail >= len(r.data) {
		tail -= len(r.data)
	}
	r.data[tail] = x
	r.used += 1
}

// ensures: result == 3
constant_table :: proc() -> int {
	table := [?]int{3, 1, 2}
	best := 0
	// invariant: best <= 3 && (index > 0 ==> best == 3)
	for x in table {
		best = max(best, x)
	}
	return best
}

@(private)
unused_import :: proc(s: []int) -> bool {
	return slice.contains(s, 0)
}
