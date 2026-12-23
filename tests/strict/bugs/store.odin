// The other half of the bugs in use.odin: what these do with memory is only known from their bodies.
package bugs

Item :: struct {
	name: string,
	next: ^Item,
	id:   int,
}

Store :: struct {
	items: [dynamic]Item,
	names: map[int]string,
	best:  ^Item,
	bytes: []u8,
}

store_free :: proc(s: ^Store) {
	delete(s.items)
	delete(s.names)
	free(s.best)
	delete(s.bytes)
	s^ = {}
}

store_drop_bytes :: proc(s: ^Store) {
	delete(s.bytes)
}

store_add :: proc(s: ^Store, id: int) {
	append(&s.items, Item{id = id})
}

store_add_twice :: proc(s: ^Store, id: int) {
	store_add(s, id)
	store_add(s, id)
}

store_first :: proc(s: ^Store) -> ^Item {
	return &s.items[0]
}

store_bytes :: proc(s: ^Store) -> []u8 {
	return s.bytes
}

item_free :: proc(i: ^Item) {
	free(i)
}

item_free_if :: proc(i: ^Item, yes: bool) {
	if yes {
		item_free(i)
	}
}

bytes_free :: proc(b: []u8) {
	delete(b)
}

pick :: proc(a, b: []u8, first: bool) -> []u8 {
	return a if first else b
}

scratch :: proc() -> []u8 {
	return make([]u8, 4, context.temp_allocator)
}

reset_scratch :: proc() {
	free_all(context.temp_allocator)
}
