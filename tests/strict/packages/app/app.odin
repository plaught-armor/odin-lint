// Bugs that show only when the imported package is looked into.
package app

import "../outside" // trusted: only adds numbers
import "../pool"

right :: proc() -> int {
	p: pool.Pool
	pool.init(&p)
	defer pool.destroy(&p)
	pool.add(&p, 1)
	return pool.first(&p).id
}

grown_across :: proc() -> int {
	p: pool.Pool
	pool.init(&p)
	defer pool.destroy(&p)
	pool.add(&p, 1)
	item := pool.first(&p)
	pool.add(&p, 2)
	return item.id // want
}

freed_across :: proc() -> int {
	p: pool.Pool
	pool.init(&p)
	pool.add(&p, 1)
	item := pool.first(&p)
	pool.destroy(&p)
	return item.id // want
}

freed_twice_across :: proc() {
	p: pool.Pool
	pool.init(&p)
	pool.free_name(&p)
	pool.free_name(&p) // want
}

returned_across :: proc() -> ^pool.Item {
	p: pool.Pool
	pool.init(&p)
	pool.add(&p, 1)
	return pool.first(&p) // want
}

trusted :: proc() -> int {
	values := make([]int, 4)
	defer delete(values)
	return outside.total(values)
}
