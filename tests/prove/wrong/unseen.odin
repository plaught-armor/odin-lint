package wrong

import "core:encoding/endian"
import "core:mem"
import "core:slice"

Report :: proc(level: int)

Station :: struct {
	count:  int,
	notes:  [8]u8,
	report: Report,
}

reports_made: int

// ensures: true
may_be_nil :: proc(report: Report) {
	report(1) // want
}

// ensures: true
field_may_be_nil :: proc(s: ^Station) {
	s.report(1) // want
}

// ensures: result == 1
trusts_callback :: proc(callback: proc() -> int) -> int {
	if callback == nil {
		return 1
	}
	return callback() // want
}

// ensures: result == 3
memory_stays :: proc(s: ^Station) -> int {
	s.count = 3
	if s.report != nil {
		s.report(1)
	}
	return s.count // want
}

// ensures: reports_made == 0
global_stays :: proc(report: Report) {
	reports_made = 0
	if report != nil {
		report(1)
	}
} // want

// ensures: reports_made == old(reports_made)
unread_global_stays :: proc(report: Report) {
	if report != nil {
		report(1)
	}
} // want

// ensures: result
unread_memory_stays :: proc(report: Report, x: ^int) -> bool {
	if report != nil {
		report(1)
	}
	assert(x^ == 5) // want
	return true
}

// ensures: old(x^) == x^
unread_until_the_end :: proc(report: Report, x: ^int) {
	if report != nil {
		report(1)
	}
} // want

// ensures: result == old(x^)
one_side :: proc(report: Report, x: ^int, ask: bool) -> int {
	if ask && report != nil {
		report(1)
	}
	return x^ // want
}

reports :: proc(report: Report) {
	if report != nil {
		report(2)
	}
}

// ensures: result == 3
through_another :: proc(s: ^Station) -> int {
	s.count = 3
	reports(s.report)
	return s.count // want
}

// ensures: result == 3
reports_in_a_loop :: proc(s: ^Station) -> int {
	s.count = 3
	for _ in 0 ..< 4 {
		reports(s.report)
	}
	return s.count // want
}

// requires: len(xs) > 0
// ensures: true
first_given :: proc(xs: ..int) -> int {
	return xs[0]
}

// ensures: true
gives_none :: proc() -> int {
	return first_given() // want
}

// ensures: result == 1
gives_other :: proc() -> int {
	sum :: proc(xs: ..int) -> int {
		return xs[1]
	}
	return sum(1, 2) // want
}

// ensures: result == 7
library_writes :: proc(xs: []int) -> int {
	if len(xs) == 0 {
		return 7
	}
	xs[0] = 7
	slice.reverse(xs)
	return xs[0] // want
}

// ensures: s.notes[2] == 0
library_writes_part :: proc(s: ^Station) {
	s.notes[2] = 0
	endian.put_u16(s.notes[2:4], .Little, 9)
} // want

// ensures: true
bad_range_for_library :: proc(s: ^Station, n: int) {
	endian.put_u16(s.notes[n:], .Little, 9) // want
}

// ensures: result == 1
callback_changes_local :: proc(change: proc(x: ^int)) -> int {
	if change == nil {
		return 1
	}
	n := 1
	change(&n)
	return n // want
}

// ensures: result == 1
library_changes_local :: proc() -> int {
	xs := [3]int{1, 2, 3}
	slice.reverse(xs[:])
	return xs[0] // want
}

// ensures: result == 1
named_argument :: proc(s: ^Station) -> int {
	s.notes[0] = 1
	slice.reverse(array = s.notes[:])
	return int(s.notes[0]) // want
}

// ensures: s.count == 1
whole_and_part :: proc(s, other: ^Station) {
	s.count = 1
	slice.reverse(other.notes[:])
	mem.copy(s, other, size_of(Station))
} // want
