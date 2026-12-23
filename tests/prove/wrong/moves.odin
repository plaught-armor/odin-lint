package wrong

// Loops that change where they write to while they run.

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

// `x.list` is not `g.list`.
// prove
list_of_element :: proc(g: ^Lists) {
	if len(g.list) != 0 || len(g.arr[0].list) != 1 || len(g.arr[1].list) != 1 || len(g.arr[2].list) != 1 {
		return
	}
	first := g.arr[0].list
	first[0] = 7
	for &x in g.arr {
		if len(x.list) == 1 {
			x.list[0] = 1
		}
	}
	assert(first[0] == 7) // want
}

// prove
list_replaced :: proc(g: ^Lists, other: []int, n: int) {
	if len(other) != 1 {
		return
	}
	for &x in g.arr {
		x.list = make([]int, 1)
		other[0] = 7
		for _ in 0 ..< n {
			x.list = other
			x.list[0] = 1
		}
		assert(other[0] == 7) // want
	}
}

// prove
pointer_replaced :: proc(pp: ^^Link, a, b: ^Link, n: int) {
	if a == nil || b == nil || a == b || pp == nil {
		return
	}
	pp^ = a
	b.val = 7
	for _ in 0 ..< n {
		pp^ = b
		pp^.val = 1
	}
	assert(b.val == 7) // want
}
