// Bugs that depend on the order things happen in, or on less common syntax.
package bugs

import "core:fmt"

store_grow_index :: proc(s: ^Store) -> int {
	store_add(s, 1)
	return 0
}

grown_in_argument :: proc(s: ^Store) {
	two(&s.items[0], store_grow_index(s)) // want
}

two :: proc(i: ^Item, n: int) {
	i.id = n
}

grown_in_index :: proc(s: ^Store) -> int {
	b := s.items[:]
	return b[store_grow_index(s)].id // want
}

grown_in_literal :: proc(s: ^Store) -> int {
	p := Pair_At{&s.items[0], store_grow_index(s)} // want
	return p.item.id
}

Pair_At :: struct {
	item: ^Item,
	at:   int,
}

grown_in_return :: proc(s: ^Store) -> (^Item, int) {
	return &s.items[0], store_grow_index(s) // want
}

both_freed :: proc(a, b: ^Item) {
	free(a)
	free(b)
}

same_twice :: proc() {
	p := new(Item)
	both_freed(p, p) // want
}

stored_in_itself :: proc() {
	p := new(Item)
	p.next = p
	item_free(p) // want
}

Tree :: struct {
	left, right: ^Tree,
	id:          int,
}

tree_free :: proc(t: ^Tree) {
	if t == nil {
		return
	}
	tree_free(t.left)
	tree_free(t.right)
	free(t)
}

child_after_tree :: proc(t: ^Tree) -> int {
	child := t.left
	tree_free(t)
	return child.id // want
}

child_in_two_places :: proc(t: ^Tree) -> int {
	t.right = t.left
	return t.left.id // want
}

child_freed :: proc(t: ^Tree) -> int {
	tree_free(t.left)
	if t.left != nil { // want
		return t.left.id // want
	}
	return 0
}

Points_In :: struct {
	data: [4]u8,
	part: []u8,
}

points_into_itself :: proc() -> Points_In {
	p: Points_In
	p.part = p.data[:]
	return p // want
}

Held :: union {
	^Item,
	int,
}

out_of_union :: proc(h: ^Held) -> int {
	if p, ok := h.(^Item); ok {
		free(p) // want
	}
	return 0
}

changed_in_switch :: proc(h: ^Held) {
	switch &v in h {
	case ^Item:
		h^ = 3
		v.id = 1 // want
	case int:
		v = 4
	}
}

changed_value_in_switch :: proc() -> int {
	Inline :: union {
		Item,
		int,
	}
	h: Inline = Item{}
	switch &v in h {
	case Item:
		h = 3
		return v.id // want
	case int:
	}
	return 0
}

in_maybe :: proc() -> int {
	m: Maybe(^Item) = new(Item)
	p := m.?
	free(p) // want
	return m.?.id
}

array_copied :: proc() -> int {
	a: [2]^Item
	a[0] = new(Item)
	b := a
	free(a[0])
	return b[0].id // want
}

rows_shared :: proc(rows: [][dynamic]int, other: ^[dynamic][dynamic]int) {
	append(other, ..rows) // want
}

rows_copied :: proc(to, from: [][dynamic]int) {
	copy(to, from) // want
}

temp_in_struct :: proc() -> int {
	i := Item {
		name = "a",
	}
	names := [1]string{fmt.tprint(i.id)}
	free_all(context.temp_allocator)
	return len(names[0]) + int(names[0][0]) // want
}

freed_as_bytes :: proc(name: string) -> string {
	b := transmute([]u8)name
	delete(b) // want
	return name
}

freed_in_or_else :: proc(s: ^Store, m: map[int]int) -> u8 {
	b := s.bytes
	n := m[1] or_else drop_and_count(s)
	return b[n] // want
}

drop_and_count :: proc(s: ^Store) -> int {
	delete(s.bytes)
	s.bytes = nil
	return 0
}

freed_by_condition :: proc(s: ^Store) -> u8 {
	b := s.bytes
	if len(b) > 1 && drop_and_count(s) == 0 {
		return 0
	}
	return b[0] // want
}

freed_then_continue :: proc(items: []^Item) -> int {
	p := new(Item)
	total := 0
	for item in items {
		total += p.id // want
		if item.id == 2 {
			free(p) // want
			continue
		}
		total += 1
	}
	return total
}

falls_through :: proc(n: int) -> int {
	p := new(Item)
	switch n {
	case 0:
		free(p)
		fallthrough
	case 1:
		return p.id // want
	}
	return 0
}

other_context :: proc(s: ^Store) {
	context.allocator = context.temp_allocator // want
	s.bytes = make([]u8, 4)
}

static_local :: proc(p: ^Item) {
	@(static) kept: ^Item // want
	kept = p // want
}

resized_under_slice :: proc() -> int {
	list := make([dynamic]int, 4)
	defer delete(list)
	part := list[1:3]
	resize(&list, 100)
	return part[0] // want
}

deleted_values :: proc() -> int {
	lists: [dynamic][dynamic]int
	append(&lists, make([dynamic]int, 3))
	for l in lists {
		delete(l)
	}
	return len(lists[0]) + lists[0][0] // want
}

string_bytes :: proc() -> string {
	b := make([]u8, 3)
	defer delete(b)
	s := string(b)
	return s // want
}

literal_arg_kept :: proc(s: ^Store) {
	keep(s, {id = 1})
}

keep :: proc(s: ^Store, i: Item) {
	i := i
	s.best = &i // want
}

part_of_param_by_value :: proc(p: Points_In) -> []u8 {
	p := p
	b := p.data[1:]
	return b // want
}

// Set on one way only, so what it returns has two kinds of owner.
set_by_name :: proc(s: ^Store, fresh: bool) -> (out: []Item) {
	if fresh {
		out = make([]Item, 4)
		return // want
	}
	return s.items[:] // want
}
