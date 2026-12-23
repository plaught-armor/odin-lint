// Right code that strict mode still refuses, on the lines marked `// want`. Rewrite it, or mark it `// unsafe: reason`.
package limits

Item :: struct {
	next: ^Item,
	id:   int,
}

Store :: struct {
	bytes: []u8,
	view:  []u8,
}

// An owner that changes its name: free it by the name it was made with.
freed_by_other_name :: proc() {
	p := new(Item)
	q := p
	free(q) // want
}

swapped :: proc() {
	a, b := new(Item), new(Item)
	a, b = b, a
	free(a) // want
	free(b) // want
}

// Move it out with a procedure that returns the rest, or free it recursively.
list_free :: proc(list: ^Item) {
	at := list
	for at != nil {
		next := at.next
		free(at) // want
		at = next
	}
}

// An owner and a part of it, returned together.
whole_and_part :: proc() -> (whole: []u8, part: []u8) {
	whole = make([]u8, 8)
	part = whole[2:]
	return // want
}

// A borrow kept in a struct: this counts as handing `view` over for good.
store_set_view :: proc(s: ^Store, view: []u8) {
	s.view = view
}

store_views :: proc(s: ^Store) {
	b := make([]u8, 4)
	store_set_view(s, b)
	b[0] = 1 // want
	s.view = nil
	delete(b) // want
}
