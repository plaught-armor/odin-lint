package app

import "../pool"

// Here Inner holds an Outer, in pool it is the other way round. Right code, but the names go in a circle.
Inner :: struct {
	outer: pool.Outer, // want
}

inner_of :: proc(i: ^Inner) -> int {
	return i.outer.inner.n
}
