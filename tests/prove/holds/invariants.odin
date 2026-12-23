package holds

// Invariants of structs.

MOST_BEADS :: 8

// A string of beads.
// invariant: 0 <= n && n <= len(at)
Beads :: struct {
	at:     [MOST_BEADS]f32,
	n:      int,
	// invariant: 0 < size && size <= MOST_BEADS
	size:   int, // of each
}

// invariant: forall i in 0..<len(order): 0 <= order[i] && order[i] < len(names)
Index :: struct {
	order: []int,
	names: []string,
}

Box :: struct {
	main:  Beads,
	spare: [3]Beads,
	index: Index,
}

Side :: enum {
	Left,
	Right,
}

Pair_Of_Beads :: struct {
	sides: [Side]Beads,
}

// prove
last_bead :: proc(b: Beads) -> f32 {
	return b.n == 0 ? 0 : b.at[b.n - 1]
}

// prove
add_bead :: proc(b: ^Beads, at: f32) -> bool {
	if b.n == len(b.at) {
		return false
	}
	b.at[b.n] = at
	b.n += 1
	return true
}

// prove
add_twice :: proc(b: ^Beads) {
	add_bead(b, 1)
	add_bead(b, 2)
	for i in 0 ..< b.n {
		b.at[i] += 1
	}
}

// The loop keeps the invariant without being told to.
// prove
fill_beads :: proc(b: ^Beads, times: int) {
	for i in 0 ..< times {
		if !add_bead(b, f32(i)) {
			break
		}
	}
}

// prove
fill_own_beads :: proc(times: int) -> Beads {
	b := Beads{size = 1}
	for i in 0 ..< times {
		add_bead(&b, f32(i))
	}
	return b
}

// makes: b
start :: proc(b: ^Beads, size: int) {
	b^ = {size = clamp(size, 1, MOST_BEADS)}
}

// prove
starts :: proc() -> int {
	b: Beads
	start(&b, 3)
	add_bead(&b, 1)
	return MOST_BEADS / b.size
}

// prove
name_of :: proc(x: Index, i: int) -> string {
	if i < 0 || i >= len(x.order) {
		return ""
	}
	return x.names[x.order[i]]
}

// prove
name_in_box :: proc(b: ^Box) -> string {
	return name_of(b.index, 0)
}

// prove
sum_of_sizes :: proc(all: []Beads) -> int {
	sum := 0
	for b in all {
		if sum < 1000 {
			sum += MOST_BEADS / b.size
		}
	}
	return sum
}

// prove
grow_all :: proc(all: []Beads) {
	for i in 0 ..< len(all) {
		add_bead(&all[i], 0)
	}
}

// prove
in_a_box :: proc(b: ^Box) {
	add_bead(&b.main, 1)
	b.main.at[b.spare[1].n / 2] = 1 / f32(b.spare[2].size)
}

// prove
of_a_side :: proc(p: ^Pair_Of_Beads, side: Side) -> int {
	return MOST_BEADS / p.sides[.Left].size
}

// prove
make_beads :: proc(size: int) -> (b: Beads, ok: bool) {
	if size < 1 || size > MOST_BEADS {
		return {}, false
	}
	return {size = size}, true
}

// prove
use_made :: proc(size: int) -> int {
	b, ok := make_beads(size)
	if !ok {
		return 0
	}
	return MOST_BEADS / b.size
}

// prove
maybe_beads :: proc(b: ^Beads) -> int {
	return b == nil ? 0 : MOST_BEADS / b.size
}

// A variable of an invariant and a parameter can have the same name.
// prove
named_i :: proc(i: Index) -> string {
	return len(i.order) == 0 ? "" : i.names[i.order[0]]
}
