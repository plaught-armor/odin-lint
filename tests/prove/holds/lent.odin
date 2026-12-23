package holds

// The address of a part of something bigger, given to a procedure.

Vec :: [2]int

Room :: struct {
	at:    Vec,
	size:  [4]Vec,
	stack: Stack,
	list:  [dynamic]int,
	doors: int,
}

// requires: -100 < v.x && v.x < 100 && -100 < v.y && v.y < 100
// requires: -100 < by.x && by.x < 100 && -100 < by.y && by.y < 100
// ensures: v.x == old(v.x) + by.x && v.y == old(v.y) + by.y
move :: proc(v: ^Vec, by: Vec) {
	v^ += by
}

// No contract, so it is looked at from the inside.
widen :: proc(v: ^Vec) {
	v.x = 7
}

// ensures: r.at == Vec{0, 1}
// ensures: r.doors == old(r.doors) && r.size == old(r.size)
move_field :: proc(r: ^Room) {
	r.at = {0, 0}
	move(&r.at, {0, 1})
}

// requires: 0 <= i && i < 4
// ensures: r.size[i].x == 7 && r.size[i].y == old(r.size[i].y)
// ensures: forall k in 0..<4: k != i ==> r.size[k] == old(r.size[k])
// ensures: r.at == old(r.at)
widen_one :: proc(r: ^Room, i: int) {
	widen(&r.size[i])
}

// requires: r.stack.count == 0
// ensures: r.stack.count == 2 && r.stack.items[0] == 5 && r.stack.items[1] == 6
push_two :: proc(r: ^Room) {
	stack_push(&r.stack, 5)
	stack_push(&r.stack, 6)
}

// ensures: len(r.list) == old(len(r.list)) + 1 && r.list[len(r.list) - 1] == 3
// ensures: r.doors == old(r.doors)
push_list :: proc(r: ^Room) {
	push(&r.list, 3)
}

// ensures: a^ == old(b^) && b^ == old(a^)
swap_them :: proc(a, b: ^Vec) {
	a^, b^ = b^, a^
}

// ensures: r.size[0] == old(r.size[1]) && r.size[1] == old(r.size[0]) && r.at == old(r.size[2])
swap_parts :: proc(r: ^Room) {
	swap_them(&r.size[0], &r.size[1])
	swap_them(&r.at, &r.size[2])
}

// requires: len(rooms) > 2
// ensures: rooms[1].at.x == 7 && rooms[1].doors == old(rooms[1].doors)
// ensures: forall k in 0..<len(rooms): k != 1 ==> rooms[k].at == old(rooms[k].at)
one_of_many :: proc(rooms: []Room) {
	widen(&rooms[1].at)
}

// ensures: r.doors == old(r.doors)
// ensures: forall k in 0..<4: r.size[k].x == 7
widen_all :: proc(r: ^Room) {
	// invariant: forall k in 0..<i: r.size[k].x == 7
	for i in 0 ..< 4 {
		widen(&r.size[i])
	}
}

// ensures: result == 7
local_part :: proc() -> int {
	r: Room
	widen(&r.at)
	return r.at.x
}
