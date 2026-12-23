package refused

// Slices of arrays inside something bigger that the prover cannot follow.

Bag :: struct {
	at:   [4]int,
	n:    int,
}

Kept :: struct {
	s: []int,
}

// ensures: true
write_both :: proc(s: []int, b: ^Bag) {
	if len(s) > 0 {
		s[0] = 1
	}
	b.at[0] = 2
}

// ensures: true
keep_slice :: proc(k: ^Kept, s: []int) {
	k.s = s
}

// ensures: len(s) > 0 ==> result != nil
first_of :: proc(s: []int) -> ^int {
	return len(s) > 0 ? &s[0] : nil
}

// ensures: true
cut_sees_the_whole :: proc(b: ^Bag) {
	write_both(b.at[:], b) // want
}

// ensures: true
is_kept :: proc(b: ^Bag, k: ^Kept) {
	keep_slice(k, b.at[:]) // want
}

// ensures: true
cut_given_back :: proc(b: ^Bag) {
	first := first_of(b.at[:]) // want
	if first != nil {
		first^ = 1
	}
}

// ensures: true
slice_returned :: proc(b: ^Bag) -> []int {
	return b.at[:2] // want
}

// ensures: true
slice_named :: proc(b: ^Bag) -> int {
	s := b.at[:2] // want
	b.at[0] = 1
	return s[0]
}
