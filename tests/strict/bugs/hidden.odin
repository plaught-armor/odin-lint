// The same bugs, reached in ways that hide them.
package bugs

import "core:slice"

Pair :: struct {
	a, b: ^Item,
}

View :: struct {
	bytes: []u8,
	at:    int,
}

Cell :: struct {
	list: [dynamic]int,
}

Grid :: struct {
	cells: [dynamic]Cell,
	by_id: map[int]Cell,
}

view_of :: proc(b: []u8) -> View {
	return {bytes = b}
}

in_a_struct :: proc() -> u8 {
	b := make([]u8, 4)
	v := view_of(b)
	delete(b)
	return v.bytes[0] // want
}

in_a_struct_returned :: proc() -> View {
	b := make([]u8, 4)
	defer delete(b)
	return view_of(b) // want
}

in_an_array :: proc() -> int {
	p := new(Item)
	list := [2]^Item{p, p}
	free(list[0]) // want
	free(p)
	return 0
}

same_owner_twice :: proc() -> Pair {
	p := new(Item)
	return {p, p} // want
}

element_freed_twice :: proc(list: []^Item) {
	free(list[0])
	free(list[0]) // want
}

inner_list_grown :: proc(g: ^Grid) -> int {
	first := &g.cells[0].list[0]
	append(&g.cells[0].list, 1)
	return first^ // want
}

outer_list_grown :: proc(g: ^Grid) -> int {
	cell := &g.cells[0]
	append(&g.cells, Cell{})
	return len(cell.list) // want
}

copied_element :: proc(g: ^Grid) {
	cell := g.cells[0]
	append(&cell.list, 1) // want
}

element_added_again :: proc(g: ^Grid) -> int {
	append(&g.cells, g.cells[0])
	return len(g.cells[1].list) // want
}

removed_and_freed :: proc(g: ^Grid) {
	cell := g.cells[0]
	ordered_remove(&g.cells, 0)
	delete(cell.list) // want
}

map_deleted_in_loop :: proc(g: ^Grid) {
	for key, &cell in g.by_id { // want
		delete_key(&g.by_id, key)
		append(&cell.list, 1) // want
	}
}

parameter_reused :: proc(p: ^Item) {
	q := p
	item_free(p)
	item_free(q) // want
}

recursive_free :: proc(p: ^Item, depth: int) {
	if depth > 0 {
		recursive_free(p, depth - 1)
		return
	}
	free(p)
}

after_recursive_free :: proc() -> int {
	p := new(Item)
	recursive_free(p, 3)
	return p.id // want
}

even_free :: proc(s: ^Store, n: int) {
	if n == 0 {
		delete(s.bytes)
		return
	}
	odd_free(s, n - 1)
}

odd_free :: proc(s: ^Store, n: int) {
	if n > 0 {
		even_free(s, n - 1)
	}
}

after_mutual_free :: proc(s: ^Store) {
	b := s.bytes
	odd_free(s, 3)
	b[0] = 1 // want
}

through_pointer_to_pointer :: proc() -> int {
	p := new(Item)
	pp := &p
	free(pp^)
	return p.id // want
}

replaced_through_pointer :: proc(p: ^^Item) {
	free(p^)
	p^ = new(Item)
}

old_after_replace :: proc() -> int {
	p := new(Item)
	defer free(p)
	old := p
	replaced_through_pointer(&p)
	return old.id // want
}

struct_overwritten :: proc() -> u8 {
	s: Store
	s.bytes = make([]u8, 4)
	b := s.bytes
	delete(s.bytes)
	s = {}
	return b[0] // want
}

picked_borrow :: proc(s: ^Store, yes: bool) -> u8 {
	other := make([]u8, 4)
	b := other if yes else s.bytes
	delete(other)
	return b[0] // want
}

or_else_borrow :: proc(g: ^Grid) -> int {
	cell := g.by_id[1] or_else Cell{}
	delete(g.by_id)
	g.by_id = nil
	return cell.list[0] // want
}

called_through_value :: proc(p: ^Item) {
	f := item_free // want
	f(p)
}

callback :: proc(p: ^Item, f: proc(p: ^Item)) -> int {
	f(p)
	return p.id
}

gives_callback :: proc() -> int {
	return callback(new(Item), item_free) // want
}

saved: ^Item // want

keeps_in_global :: proc(p: ^Item) {
	saved = p // want
}

slice_of_struct_literal :: proc() -> []int {
	return slice_of({1, 2, 3})
}

slice_of :: proc(a: [3]int) -> []int {
	a := a
	b := a[:]
	return b // want
}

freed_in_defer_block :: proc() -> []u8 {
	b := make([]u8, 4)
	defer {
		reset_scratch()
		bytes_free(b)
	}
	return b[1:] // want
}

left_by_break :: proc() -> int {
	p := new(Item)
	for {
		if p.id == 0 {
			free(p)
			break
		}
	}
	return p.id // want
}

left_by_label :: proc(n: int) -> int {
	p := new(Item)
	outer: for i in 0 ..< n {
		for j in 0 ..< n {
			if i == j {
				item_free(p)
				break outer
			}
		}
	}
	return p.id // want
}

next_of_freed :: proc(list: ^Item) {
	for at := list; at != nil; at = at.next {
		free(at) // want
	}
}

sorted_owners :: proc(lists: [][dynamic]int) {
	other := slice.clone(lists) // want
	delete(other)
}

poly_free :: proc(p: ^$T) {
	free(p)
}

after_poly_free :: proc() -> int {
	p := new(Item)
	poly_free(p)
	return p.id // want
}

group_free :: proc {
	item_free,
	bytes_free,
}

after_group_free :: proc() -> int {
	p := new(Item)
	group_free(p)
	return p.id // want
}

nested_proc :: proc() -> int {
	drop :: proc(p: ^Item) {
		free(p)
	}
	p := new(Item)
	drop(p)
	return p.id // want
}

kept_in_result :: proc(s: ^Store) -> (out: Pair) {
	i: Item
	out.a = &i
	return // want
}

own_and_borrow :: proc() -> (own: []u8, part: []u8) {
	own = make([]u8, 8)
	part = own[2:]
	return // want
}

part_after_own :: proc() -> u8 {
	own, part := own_and_borrow()
	delete(own)
	return part[0]
}
