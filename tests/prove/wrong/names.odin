package wrong

// Names for parts, `x := &g.shot[i]`.

Shot :: struct {
	hits: int,
	left: []int,
	next: ^Shot,
}

Score :: struct {
	hits: int,
}

Shots :: struct {
	shot:  [4]Shot,
	score: Score,
	spare: Shot,
	left:  []int,
	list:  [dynamic]int,
	next:  ^Shot,
	count: int,
}

// requires: 0 <= i && i < 4
// ensures: g.shot[i].hits == old(g.shot[i].hits)
named_write :: proc(g: ^Shots, i: int) {
	s := &g.shot[i]
	s.hits = 3
} // want

// prove
named_index :: proc(g: ^Shots, i: int) {
	s := &g.shot[i] // want
	s.hits = 3
}

// requires: g.count == 1
// ensures: g.shot[2].hits == 7
place_of_later :: proc(g: ^Shots) {
	s := &g.shot[g.count]
	g.count += 1
	s.hits = 7
} // want

// ensures: g.spare.hits == old(g.spare.hits)
named_in_a_loop :: proc(g: ^Shots, n: int) {
	s := &g.spare
	for i in 0 ..< n {
		s.hits = i
	}
} // want

// ensures: g.shot[0].hits == old(g.shot[0].hits)
made_in_a_loop :: proc(g: ^Shots, n: int) {
	for i in 0 ..< 4 {
		s := &g.shot[i]
		s.hits = n
	}
} // want

hit_it :: proc(s: ^Score) {
	s.hits = 5
}

// ensures: g.score.hits == old(g.score.hits)
lent_by_name :: proc(g: ^Shots) {
	s := &g.score
	hit_it(s)
} // want

// ensures: g.score.hits == old(g.score.hits)
lent_in_a_loop :: proc(g: ^Shots, n: int) {
	s := &g.score
	for _ in 0 ..< n {
		hit_it(s)
	}
} // want

// `s.left` is not `g.left`.
// prove
left_of_part :: proc(g: ^Shots, n: int) {
	if len(g.left) != 1 || len(g.spare.left) != 1 {
		return
	}
	first := g.spare.left
	first[0] = 7
	for _ in 0 ..< n {
		s := &g.spare
		if len(s.left) == 1 {
			s.left[0] = 1
		}
	}
	assert(first[0] == 7) // want
}

// prove
left_replaced :: proc(g: ^Shots, other: []int, n: int) {
	if len(other) != 1 {
		return
	}
	s := &g.spare
	s.left = make([]int, 1)
	other[0] = 7
	for _ in 0 ..< n {
		s.left = other
		s.left[0] = 1
	}
	assert(other[0] == 7) // want
}

// The same, but the change does not go through the name.
// prove
left_replaced_behind :: proc(g: ^Shots, other: []int, n: int) {
	if len(other) != 1 {
		return
	}
	s := &g.spare
	s.left = make([]int, 1)
	other[0] = 7
	for _ in 0 ..< n {
		g.spare.left = other
		s.left[0] = 1
	}
	assert(other[0] == 7) // want
}

// prove
next_replaced :: proc(g: ^Shots, a, b: ^Shot, n: int) {
	if a == nil || b == nil || a == b {
		return
	}
	next := &g.next
	next^ = a
	b.hits = 7
	for _ in 0 ..< n {
		next^ = b
		next^.hits = 1
	}
	assert(b.hits == 7) // want
}

// ensures: len(g.list) == old(len(g.list))
grown_by_name :: proc(g: ^Shots, n: int) {
	list := &g.list
	for _ in 0 ..< n {
		append(list, 1)
	}
} // want
