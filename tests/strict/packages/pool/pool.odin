// Imported by app: what it does to its arguments has to be known there.
package pool

Item :: struct {
	id: int,
}

Pool :: struct {
	items: [dynamic]Item,
	name:  []u8,
}

init :: proc(p: ^Pool) {
	p.items = make([dynamic]Item)
	p.name = make([]u8, 8)
}

add :: proc(p: ^Pool, id: int) {
	append(&p.items, Item{id})
}

first :: proc(p: ^Pool) -> ^Item {
	return &p.items[0]
}

destroy :: proc(p: ^Pool) {
	delete(p.items)
	delete(p.name)
	p^ = {}
}

free_name :: proc(p: ^Pool) {
	delete(p.name)
}

in_here_too :: proc() -> int {
	values := make([]int, 4)
	delete(values)
	return values[0] // want
}

Inner :: struct {
	n: int,
}

Outer :: struct {
	inner: Inner, // want
}
