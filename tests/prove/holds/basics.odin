package holds

// Everything here is right, and the prover has to find that out.

// ensures: forall i in 0..<len(s): result >= s[i]
// ensures: exists i in 0..<len(s): result == s[i]
largest :: proc(s: []int) -> int {
	assert(len(s) > 0)
	best := s[0]
	// invariant: forall k in 0..<index: best >= s[k]
	// invariant: exists k in 0..<len(s): best == s[k]
	for v in s {
		if v > best {
			best = v
		}
	}
	return best
}

// requires: lo <= hi
// ensures: lo <= result && result <= hi
// ensures: lo <= x && x <= hi ==> result == x
clamp_to :: proc(x, lo, hi: int) -> int {
	if x < lo {
		return lo
	}
	return x > hi ? hi : x
}

// requires: forall i, j in 0..<len(s): i <= j ==> s[i] <= s[j]
// ensures: found ==> 0 <= at && at < len(s) && s[at] == want
// ensures: !found ==> forall i in 0..<len(s): s[i] != want
find :: proc(s: []int, want: int) -> (at: int, found: bool) {
	lo, hi := 0, len(s)
	// invariant: 0 <= lo && lo <= hi && hi <= len(s)
	// invariant: forall i in 0..<lo: s[i] < want
	// invariant: forall i in hi..<len(s): s[i] > want
	for lo < hi {
		mid := lo + (hi - lo) / 2
		switch {
		case s[mid] == want:
			return mid, true
		case s[mid] < want:
			lo = mid + 1
		case:
			hi = mid
		}
	}
	return
}

// ensures: a^ == old(b^) && b^ == old(a^)
swap :: proc(a, b: ^int) {
	a^, b^ = b^, a^
}

// ensures: forall i in 0..<len(s): s[i] == value
fill :: proc(s: []u8, value: u8) {
	// invariant: forall k in 0..<index: s[k] == value
	for &x in s {
		x = value
	}
}

// requires: 0 <= i && i < len(s) && 0 <= j && j < len(s)
// ensures: s[i] == old(s[j]) && s[j] == old(s[i])
// ensures: forall k in 0..<len(s): k != i && k != j ==> s[k] == old(s[k])
swap_at :: proc(s: []int, i, j: int) {
	s[i], s[j] = s[j], s[i]
}

// ensures: forall i in 0..<len(s): s[i] == old(s[len(s) - 1 - i])
reverse :: proc(s: []int) {
	n := len(s)
	// invariant: forall k in 0..<i: s[k] == old(s[len(s) - 1 - k]) && s[n - 1 - k] == old(s[k])
	// invariant: forall k in i..<n - i: s[k] == old(s[k])
	for i in 0 ..< n / 2 {
		s[i], s[n - 1 - i] = s[n - 1 - i], s[i]
	}
}

Point :: struct {
	x, y: int,
}

// ensures: p.x == 0 && p.y == old(p.y)
clear_x :: proc(p: ^Point) {
	p.x = 0
}

// The compiler copies a struct and an array when it is assigned.
// ensures: result == 1
copies :: proc() -> int {
	a := Point{1, 2}
	b := a
	b.x = 5
	c := [3]int{1, 2, 3}
	d := c
	d[0] = 9
	return a.x * c[0]
}

// A view on an array sees what is written to the array.
// ensures: result == 7
views :: proc() -> int {
	a: [4]int
	s := a[1:3]
	s[0] = 7
	return a[1]
}

set :: proc(p: ^int) {
	p^ = 42
}

// What is deferred runs after the result is taken.
// ensures: result == 1
deferred :: proc() -> (result: int) {
	defer set(&result)
	result = 1
	return
}

// ensures: forall i in 0..<len(s): s[i] >= 0 ==> result == -1 || result <= i
// ensures: result >= 0 ==> result < len(s) && s[result] >= 0
first_positive :: proc(s: []int) -> int {
	found := -1
	// invariant: found == -1
	// invariant: forall k in 0..<i: s[k] < 0
	for v, i in s {
		if v < 0 {
			continue
		}
		found = i
		break
	}
	return found
}

// ensures: result == n * (n + 1) / 2
// requires: 0 <= n && n < 1000000
sum_to :: proc(n: int) -> int {
	total := 0
	// invariant: total == i * (i - 1) / 2
	for i in 1 ..= n {
		total += i
	}
	return total
}

Kind :: enum {
	Small,
	Middle,
	Big,
}

// ensures: result == .Big ==> n >= 100
// ensures: n < 10 ==> result == .Small
kind_of :: proc(n: int) -> Kind {
	switch n {
	case min(int) ..< 10:
		return .Small
	case 10 ..< 100:
		return .Middle
	}
	return .Big
}

// ensures: result <= a && result <= b && (result == a || result == b)
lower :: proc(a, b: f32) -> f32 {
	assert(a == a && b == b)
	return a < b ? a : b
}

// ensures: result == 0 || result == 1
parity :: proc(x: u32) -> u32 {
	return x & 1
}
