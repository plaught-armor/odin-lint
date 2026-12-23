package app

// Shares its name with a type in pool.
Item :: struct {
	text: []u8,
}

item_free :: proc(i: Item) {
	delete(i.text)
}

item_twice :: proc() {
	i := Item{make([]u8, 4)}
	item_free(i)
	item_free(i) // want
}
