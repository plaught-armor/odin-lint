package stale

import "base:runtime"
import "core:fmt"
import "core:strings"

Item :: struct {
	hp:   int,
	next: ^Item,
	name: string,
	arr:  [4]int,
}

World :: struct {
	items: [dynamic]Item,
}

use :: proc(p: ^int) {}
show :: proc(s: string) {}
fail :: proc() -> bool {return false}

after_append :: proc(list: ^[dynamic]int) {
	p := &list[0]
	append(list, 1)
	p^ = 2 // want
}

slice_after_append :: proc() {
	list: [dynamic]int
	s := list[:]
	append(&list, 1)
	s[0] = 2 // want
}

loop_reference :: proc(w: ^World) {
	for &x in w.items {
		append(&w.items, Item{})
		x.hp = 1 // want
	}
}

loop_removed :: proc(w: ^World) {
	for &x, i in w.items {
		unordered_remove(&w.items, i)
		x.hp += 1 // want
	}
}

field_pointer :: proc(w: ^World) {
	hp := &w.items[0].arr[1]
	ordered_remove(&w.items, 0)
	use(hp) // want
}

copied :: proc(w: ^World) {
	p := &w.items[0]
	q := p
	resize(&w.items, 10)
	q.hp = 1 // want
}

found_in_loop :: proc(w: ^World) {
	found: ^Item
	for &x in w.items {
		if x.hp == 0 {
			found = &x
			break
		}
	}
	inject_at(&w.items, 0, Item{})
	found.hp = 1 // want
}

on_one_path :: proc(list: ^[dynamic]int) {
	p := &list[0]
	if fail() {
		clear(list)
	}
	use(p) // want
}

popped_top :: proc(list: ^[dynamic]int) {
	top := &list[len(list) - 1]
	pop(list)
	use(top) // want
}

map_inserted :: proc(m: ^map[string]int) {
	p := &m["a"]
	m["b"] = 1
	p^ = 2 // want
}

map_deleted :: proc(m: map[string]int) {
	m := m
	p := &m["a"] or_else nil
	delete_key(&m, "b")
	use(p) // want
}

map_loop :: proc(m: ^map[string]int) {
	for _, &v in m {
		m["new"] = 1
		use(&v) // want
	}
}

entry :: proc(m: ^map[string]int) {
	_, value, _, _ := map_entry(m, "a")
	map_insert(m, "b", 2)
	use(value) // want
}

temp_print :: proc() {
	s := fmt.tprintf("%d", 1)
	free_all(context.temp_allocator)
	show(s) // want
}

temp_clone :: proc(name: string) {
	s := strings.clone(name, context.temp_allocator)
	t := s
	free_all(context.temp_allocator)
	show(t) // want
}

temp_list :: proc() {
	list := make([dynamic]int, context.temp_allocator)
	p := new(int, context.temp_allocator)
	free_all(context.temp_allocator)
	append(&list, 1) // want
	use(p) // want
}

temp_returned :: proc() -> string {
	defer free_all(context.temp_allocator)
	return fmt.tprint("x") // want
}

temp_guarded :: proc(name: string) -> string {
	runtime.DEFAULT_TEMP_ALLOCATOR_TEMP_GUARD()
	s := strings.to_upper(name, context.temp_allocator)
	return s // want
}

// --- nothing below is wrong ---

ok_taken_again :: proc(list: ^[dynamic]int) {
	p := &list[0]
	p^ = 1
	append(list, 1)
	p = &list[0]
	p^ = 2
}

ok_other_array :: proc(a, b: ^[dynamic]int) {
	p := &a[0]
	append(b, 1)
	p^ = 1
}

ok_value_copy :: proc(w: ^World) {
	x := w.items[0]
	next := w.items[0].next
	append(&w.items, Item{})
	x.hp = 1
	next.hp = 1
}

ok_reserved :: proc() {
	list: [dynamic]int
	reserve(&list, 10)
	append(&list, 0)
	p := &list[0]
	append(&list, 1)
	p^ = 1
}

ok_made_with_room :: proc() {
	list := make([dynamic]int, 0, 16)
	append(&list, 0)
	s := list[:]
	append(&list, 1)
	s[0] = 1
}

ok_fixed_and_plain :: proc(s: []int) {
	fixed: [4]int
	list: [dynamic]int
	p, q := &fixed[0], &s[0]
	append(&list, 1)
	p^ = 1
	q^ = 1
}

ok_pop_other :: proc(list: ^[dynamic]int) {
	p := &list[0]
	pop(list)
	p^ = 1
}

ok_remove_then_leave :: proc(w: ^World) {
	for &x, i in w.items {
		if x.hp == 0 {
			unordered_remove(&w.items, i)
			continue
		}
		x.hp -= 1
	}
}

ok_append_and_return :: proc(w: ^World) {
	p := &w.items[0]
	if fail() {
		append(&w.items, Item{})
		return
	}
	p.hp = 1
}

ok_copied_element :: proc(lists: ^[dynamic][]int) {
	first: []int
	for &x in lists {
		first = x
		break
	}
	append(lists, nil)
	first[0] = 1
}

ok_replaced :: proc(w: ^World) {
	p := &w.items[0]
	w.items = {}
	append(&w.items, Item{})
	p.hp = 1
}

ok_same_key :: proc(m: ^map[string]int) {
	p := &m["a"]
	m["a"] = 3
	p^ = 1
}

ok_get_or_insert :: proc(m: ^map[string]int, key: string) {
	p := &m[key]
	if p == nil {
		m[key] = 1
		p = &m[key]
	}
	p^ += 1
}

ok_temp_each_time :: proc() {
	for i in 0 ..< 3 {
		s := fmt.tprint(i)
		show(s)
		free_all(context.temp_allocator)
	}
}

ok_temp_copied_out :: proc() -> string {
	defer free_all(context.temp_allocator)
	s := fmt.tprint("x")
	n := len(s)
	_ = n
	return strings.clone(s)
}

ok_temp_for_caller :: proc(name: string) -> string {
	return strings.clone(name, context.temp_allocator)
}

ok_heap_after_free_all :: proc() {
	s := fmt.aprint("x")
	free_all(context.temp_allocator)
	show(s)
}
