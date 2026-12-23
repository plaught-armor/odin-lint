package holds

import "core:encoding/endian"
import "core:fmt"
import "core:slice"

Report :: proc(level: int, text: string)

Station :: struct {
	count:  int,
	notes:  [8]u8,
	report: Report,
	other:  ^Station,
}

calls_made: int

// What a callback cannot reach stays: the variables of the procedure itself.
// requires: n < 1000
// ensures: result == n + 1
keeps_locals :: proc(n: int, report: Report) -> int {
	if report == nil {
		return n + 1
	}
	kept := n
	report(1, "hello")
	return kept + 1
}

// ensures: result >= 0
asks_again :: proc(s: ^Station, xs: []int) -> int {
	if s.report != nil {
		s.report(s.count, "before")
	}
	if len(xs) == 0 || xs[0] < 0 {
		return 0
	}
	return xs[0]
}

// ensures: calls_made == 1
sets_after :: proc(report: Report) {
	if report != nil {
		report(0, "")
	}
	calls_made = 1
}

// ensures: result == 3
one_way_only :: proc(s: ^Station, loud: bool) -> int {
	s.count = 3
	if loud && s.report != nil {
		s.report(1, "x")
		s.count = 3
	}
	return s.count
}

logs :: proc(report: Report, format: string, args: ..any) {
	if report == nil {
		return
	}
	buf: [64]u8
	report(1, fmt.bprintf(buf[:], format, ..args))
}

// ensures: result == a
says_so :: proc(report: Report, a: int) -> int {
	logs(report, "a is %d, twice %s", a, "that")
	logs(report, "nothing")
	return a
}

// ensures: result == len(xs)
how_many :: proc(xs: ..int) -> int {
	return len(xs)
}

// requires: len(xs) > 0 && forall i in 0..<len(xs): xs[i] > 0
// ensures: result > 0
first_of :: proc(scale: int, xs: ..int, loud := false) -> int {
	return xs[0]
}

// ensures: result == 5
gives_many :: proc() -> int {
	first := first_of(2, 7, 8, 9)
	assert(first > 0)
	second := first_of(2, 1, loud = true)
	assert(second > 0)
	return how_many(1, 2, 3) + how_many() + how_many(4, 5)
}

// requires: len(xs) > 0 && forall i in 0..<len(xs): xs[i] > 0
passes_on :: proc(xs: []int) -> int {
	return first_of(1, ..xs)
}

// A library procedure changes only what it is given.
// ensures: result == 4
writes_there :: proc(s: ^Station, buf: []u16) -> int {
	s.count = 4
	endian.put_u32(s.notes[:4], .Little, 77)
	slice.reverse(buf)
	return s.count
}

// ensures: len(xs) > 0 ==> xs[0] == old(xs[0])
only_looks :: proc(xs: []int) -> bool {
	if len(xs) == 0 {
		return false
	}
	return slice.contains(xs, 3)
}

// Only the part that is given away changes.
// ensures: s.notes[1] == 5 && s.count == old(s.count)
writes_the_rest :: proc(s: ^Station) {
	s.notes[1] = 5
	endian.put_u16(s.notes[2:4], .Little, 9)
}
