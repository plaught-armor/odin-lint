package holds

// The other side of `wrong/moves.odin`: loops that do not change where they write to.

Listed :: struct {
	list: []int,
	n:    int,
}

Lists :: struct {
	list: []int,
	arr:  [3]Listed,
}

Link :: struct {
	val:  int,
	next: ^Link,
}

// prove
list_stays :: proc(g: ^Lists, other: []int, n: int) {
	if len(other) != 1 {
		return
	}
	for &x in g.arr {
		x.list = make([]int, 1)
		other[0] = 7
		for _ in 0 ..< n {
			x.list[0] = 1
		}
		assert(other[0] == 7)
	}
}

// prove
pointer_stays :: proc(pp: ^^Link, a, b: ^Link, n: int) {
	if a == nil || b == nil || a == b || pp == nil {
		return
	}
	pp^ = a
	b.val = 7
	for _ in 0 ..< n {
		pp^.val = 1
	}
	assert(b.val == 7)
}
