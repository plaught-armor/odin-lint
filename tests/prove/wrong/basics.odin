package wrong

// Every line marked `want` is wrong, and nothing else is.

// ensures: result == a + b
add :: proc(a, b: int) -> int {
	return a + b // want
}

// requires: 0 <= i && i <= len(s)
get :: proc(s: []int, i: int) -> int {
	return s[i] // want
}

// ensures: result > x
same :: proc(x: int) -> int {
	return x // want
}

// prove
divide :: proc(a, b: int) -> int {
	return a / b // want
}

// Only min(int) / -1 is left.
// requires: b != 0
divide_better :: proc(a, b: int) -> int {
	return a / b // want
}

// prove
narrow_it :: proc(x: int) -> u8 {
	return u8(x) // want
}

// ensures: p^ == 1
aliased :: proc(p, q: ^int) {
	p^ = 1
	q^ = 2
} // want

// Two slices can overlap.
// requires: len(a) > 0 && len(b) > 0
// ensures: a[0] == 1
overlapping :: proc(a, b: []int) {
	a[0] = 1
	b[0] = 2
} // want

// prove
follow :: proc(p: ^int) -> int {
	if p == nil {
		return 0
	}
	return p^
}

// Only one of the two is looked at.
// prove
follow_other :: proc(p, q: ^int) -> int {
	if p == nil && q == nil {
		return 0
	}
	return p^ + 0 * q^ // want
}

// The loop variable is a copy.
// ensures: forall i in 0..<len(s): s[i] == 0
no_change :: proc(s: []int) {
	for x in s {
		y := x
		y = 0
		_ = y
	}
} // want

// ensures: forall k in 0..<len(s): s[k] == 0
off_by_one :: proc(s: []int) {
	for i in 1 ..< len(s) {
		// invariant: forall k in 0..<i: s[k] == 0 // want
		s[i] = 0
	}
}

counter: int

// prove
bump :: proc() {
	counter += 1 // want
}

// ensures: counter == old(counter)
calls_bump :: proc() {
	if counter < 100 {
		bump()
	}
} // want

set :: proc(p: ^int) {
	p^ = 2
}

// ensures: result == 2
runs_late :: proc() -> (result: int) {
	defer set(&result)
	return 1 // want
}

// ensures: result >= 0
size :: proc(x: int) -> int {
	return x < 0 ? -x : x // want
}

// ensures: result <= a
least :: proc(a, b: f32) -> f32 {
	return a < b ? a : b // want
}

// requires: x > 0 && x < 0 // want
impossible :: proc(x: int) -> int {
	return x
}

// requires: x > 3
needs_more :: proc(x: int) -> int {
	return x - 3
}

// prove
gives_less :: proc() -> int {
	return needs_more(2) // want
}

// ensures: result == 100
last_turn :: proc() -> int {
	n := 0
	for i in 0 ..= 100 {
		if i == 50 {
			break
		}
		n = i
	}
	return n // want
}
