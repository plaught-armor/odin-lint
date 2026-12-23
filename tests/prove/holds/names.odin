package holds

// `x := &g.shot[i]`: a name for a part of something bigger.

Shot :: struct {
	at:   [2]int,
	from: [2]int,
	hits: int,
	left: []int,
}

Shots :: struct {
	shot:  [4]Shot,
	spare: Shot,
	row:   [4]int,
	list:  [dynamic]int,
	link:  ^Shot,
	count: int,
}

// ensures: s.at == by && s.from == old(s.from) && s.hits == old(s.hits)
shot_to :: proc(s: ^Shot, by: [2]int) {
	s.at = by
}

// requires: 0 <= i && i < 4
// ensures: g.shot[i].from == old(g.shot[i].at) && g.shot[i].at == {1, 2} && g.shot[i].hits == 3
// ensures: g.count == old(g.count) && g.spare.at == old(g.spare.at)
// ensures: forall k in 0..<4: k != i ==> g.shot[k].at == old(g.shot[k].at)
step_shot :: proc(g: ^Shots, i: int) {
	s := &g.shot[i]
	s.from = s.at
	shot_to(s, {1, 2})
	s.hits = 3
}

// The name stands for the place at its declaration.
// requires: g.count == 1
// ensures: g.shot[1].hits == 7 && g.shot[2].hits == old(g.shot[2].hits)
index_changes :: proc(g: ^Shots) {
	s := &g.shot[g.count]
	g.count += 1
	s.hits = 7
}

// ensures: forall k in 0..<4: g.shot[k].hits == 0
// ensures: g.count == old(g.count)
clear_shots :: proc(g: ^Shots) {
	// invariant: forall k in 0..<i: g.shot[k].hits == 0
	for i in 0 ..< 4 {
		s := &g.shot[i]
		s.hits = 0
	}
}

// ensures: g.spare.hits == n && g.count == old(g.count) && g.shot[0].hits == old(g.shot[0].hits)
// requires: n >= 0
count_up :: proc(g: ^Shots, n: int) {
	s := &g.spare
	s.hits = 0
	// invariant: s.hits == i
	for i in 0 ..< n {
		s.hits = i + 1
	}
}

// ensures: g.row[2] == 5 && g.row[1] == old(g.row[1])
name_of_array :: proc(g: ^Shots) {
	row := &g.row
	row[2] = 5
}

// ensures: g.spare.at.x == 9 && g.spare.at.y == old(g.spare.at.y)
name_of_name :: proc(g: ^Shots) {
	s := &g.spare
	at := &s.at
	x := &at.x
	x^ = 9
}

// ensures: len(g.list) == old(len(g.list)) + 1
grow_named :: proc(g: ^Shots) {
	list := &g.list
	append(list, 4)
}

// ensures: result == 12
name_of_local :: proc() -> int {
	g: Shots
	s := &g.shot[2]
	s.hits = 12
	return g.shot[2].hits
}

// ensures: g.spare.at == {1, 2} && g.spare.from == {3, 4} && g.spare.hits == 5 && len(g.spare.left) == 0 && result == 5
whole_part :: proc(g: ^Shots) -> int {
	s := &g.spare
	s^ = Shot{{1, 2}, {3, 4}, 5, nil}
	return s^.hits
}

// prove
list_of_part_stays :: proc(g: ^Shots, other: []int, n: int) {
	if len(other) != 1 {
		return
	}
	s := &g.spare
	s.left = make([]int, 1)
	other[0] = 7
	for _ in 0 ..< n {
		s.left[0] = 1
	}
	assert(other[0] == 7)
}
