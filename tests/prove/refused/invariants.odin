package refused

// Invariants of structs that cannot be read, or belong to nothing.

// invariant: count is small
Prose :: struct {
	count: int,
}

// invariant: 0 <= count
List_Of :: struct($T: typeid) {
	count: int,
	all:   []T,
}

// invariant: 0 <= count // want

Plain :: struct {
	count: int,
}

// prove
of_prose :: proc(p: Prose) -> int { // want
	return p.count
}

// makes: q
of_nobody :: proc(p: ^Plain) { // want
	p.count = 0
}
