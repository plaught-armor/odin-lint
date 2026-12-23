package bugs

import "core:fmt"
import "core:mem"
import "core:strings"

use_after_free :: proc() -> int {
	p := new(Item)
	free(p)
	return p.id // want
}

double_free :: proc() {
	p := new(Item)
	free(p)
	free(p) // want
}

free_in_other_file :: proc() -> int {
	p := new(Item)
	item_free(p)
	return p.id // want
}

double_free_in_other_file :: proc() {
	p := new(Item)
	item_free(p)
	item_free(p) // want
}

maybe_freed :: proc(yes: bool) -> int {
	p := new(Item)
	item_free_if(p, yes)
	return p.id // want
}

grown_under_pointer :: proc(s: ^Store) -> int {
	first := &s.items[0]
	append(&s.items, Item{})
	return first.id // want
}

grown_in_other_file :: proc(s: ^Store) -> int {
	first := &s.items[0]
	store_add_twice(s, 1)
	return first.id // want
}

both_in_other_file :: proc(s: ^Store) -> int {
	first := store_first(s)
	store_add(s, 1)
	return first.id // want
}

grown_under_slice :: proc() -> int {
	list: [dynamic]int
	defer delete(list)
	append(&list, 1)
	part := list[:]
	append(&list, 2)
	return part[0] // want
}

grown_in_loop :: proc(s: ^Store) {
	for &item in s.items { // want
		store_add(s, 1)
		item.id = 2 // want
	}
}

field_freed_in_other_file :: proc(s: ^Store) -> u8 {
	store_drop_bytes(s)
	return s.bytes[0] // want
}

field_borrow_freed :: proc() -> u8 {
	s: Store
	s.bytes = make([]u8, 4)
	b := store_bytes(&s)
	store_free(&s)
	return b[0] // want
}

free_borrow :: proc(s: ^Store) {
	b := store_bytes(s)
	delete(b) // want
}

free_borrow_in_other_file :: proc(s: ^Store) {
	b := s.bytes
	bytes_free(b) // want
}

free_part :: proc() {
	b := make([]u8, 8)
	bytes_free(b[2:]) // want
	delete(b)
}

free_literal :: proc() {
	s := "text"
	delete(s) // want
}

free_stack :: proc() {
	i: Item
	item_free(&i) // want
}

return_local :: proc() -> ^Item {
	i: Item
	p := &i
	return p // want
}

return_local_slice :: proc() -> []int {
	a: [4]int
	b := a[:]
	return b // want
}

return_freed :: proc() -> []u8 {
	b := make([]u8, 4)
	defer delete(b)
	return b // want
}

return_picked :: proc() -> []u8 {
	a := make([]u8, 4)
	defer delete(a)
	b: [4]u8
	return pick(a, b[:], true) // want
}

store_local :: proc(s: ^Store) {
	i: Item
	s.best = &i // want
}

two_owners :: proc(s: ^Store) {
	p := new(Item)
	s.best = p
	free(p) // want
}

copied_struct :: proc(s: ^Store) {
	other := s^
	store_free(&other) // want
}

freed_in_loop :: proc() {
	p := new(Item)
	for _ in 0 ..< 2 {
		free(p) // want
	}
}

used_in_next_round :: proc() -> int {
	p := new(Item)
	total := 0
	for i in 0 ..< 3 {
		total += p.id // want
		if i == 1 {
			free(p) // want
		}
	}
	return total
}

freed_on_one_path :: proc(yes: bool) {
	p := new(Item)
	if yes {
		free(p)
	}
	free(p) // want
}

freed_before_defer :: proc() {
	p := new(Item)
	defer free(p) // want
	item_free(p)
}

temp_after_reset :: proc() -> u8 {
	b := scratch()
	reset_scratch()
	return b[0] // want
}

temp_freed :: proc() {
	b := scratch()
	delete(b) // want
}

temp_stored :: proc(s: ^Store) {
	s.names[1] = fmt.tprint("x") // want
}

string_after_builder :: proc() -> string {
	b := strings.builder_make()
	strings.write_string(&b, "x")
	s := strings.to_string(b)
	strings.builder_destroy(&b)
	return s // want
}

string_after_write :: proc() -> int {
	b := strings.builder_make()
	defer strings.builder_destroy(&b)
	s := strings.to_string(b)
	strings.write_string(&b, "x")
	return len(s) + int(s[0]) // want
}

map_value_after_insert :: proc(s: ^Store) -> int {
	m := make(map[int]Item)
	defer delete(m)
	m[1] = {}
	p := &m[1]
	m[2] = {}
	return p.id // want
}

through_transmute :: proc() -> int {
	x := 1
	p := transmute(^f64)&x // want
	return int(p^)
}

through_rawptr :: proc(p: rawptr) -> int { // want
	return (^int)(p)^ // want
}

pointer_math :: proc(b: []u8) -> u8 {
	p := mem.ptr_offset(&b[0], 4) // want
	return p^
}

no_bounds :: proc(b: []u8, i: int) -> u8 {
	#no_bounds_check { // want
		return b[i]
	}
}

passed_twice :: proc(s: ^Store) {
	pair_grow(s, &s.items[0]) // want
}

pair_grow :: proc(s: ^Store, i: ^Item) {
	store_add(s, 1)
	i.id = 2
}

cleared_owner :: proc(s: ^Store) -> int {
	p := new(Item)
	q := p
	free(p)
	return q.id // want
}

switched :: proc(kind: int) -> int {
	p := new(Item)
	switch kind {
	case 1:
		free(p)
	case 2:
		return 0
	}
	return p.id // want
}

out_of_block :: proc() -> int {
	p: ^Item
	{
		i: Item
		p = &i
	}
	return p.id // want
}

uninitialized :: proc() -> int {
	p: ^Item = --- // want
	return p.id
}

item_of_union :: proc() -> int {
	Either :: union {
		int,
		Item,
	}
	e: Either = Item{}
	p := &e.(Item)
	e = 3
	return p.id // want
}
