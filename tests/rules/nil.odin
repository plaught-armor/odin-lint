package nil_cases

import "core:fmt"

Item :: struct {
	id:   int,
	next: ^Item,
	tags: [4]int,
}

find :: proc(items: []Item, id: int) -> ^Item {
	for &item in items {
		if item.id == id {
			return &item
		}
	}
	return nil
}

first_free :: proc(items: []Item) -> (item: ^Item) {
	for &it in items {
		if it.id == 0 {
			return &it
		}
	}
	return nil
}

// Nil only for a nil argument.
last :: proc(item: ^Item) -> ^Item {
	if item == nil {
		return nil
	}
	return item.next == nil ? item : last(item.next)
}

last_of_many :: proc(item: ^Item, limit: int) -> ^Item {
	if limit == 0 || item == nil {
		return nil
	}
	return item
}

// Nil only when the allocator fails.
create :: proc($T: typeid) -> ^T {
	made, err := new(T)
	if err != nil {
		return nil
	}
	return made
}

lookup :: proc(items: []Item, id: int) -> (^Item, bool) {
	item := find(items, id)
	return item, item != nil
}

field :: proc(items: []Item) -> int {
	item := find(items, 3)
	return item.id // want
}

field_set :: proc(items: []Item) {
	item := first_free(items)
	item.id = 3 // want
}

direct :: proc(items: []Item) -> int {
	return find(items, 3).id // want
}

whole :: proc(items: []Item) -> Item {
	return find(items, 3)^ // want
}

element :: proc(items: []Item) -> int {
	item := find(items, 3)
	return item.tags[1] // want
}

in_condition :: proc(items: []Item) -> bool {
	item := find(items, 3)
	return item.id == 3 && item != nil // want
}

one_path :: proc(items: []Item, id: int) -> int {
	item := find(items, id)
	if id > 4 {
		if item == nil {
			return 0
		}
	}
	return item.id // want
}

several_reasons :: proc(items: []Item) -> int {
	item := last_of_many(&items[0], len(items))
	return item.id // want
}

in_map :: proc(ages: map[string]Item) -> int {
	ages := ages
	item := &ages["bo"]
	return item.id // want
}

in_map_passed :: proc(ages: ^map[string]int) {
	age := &ages["bo"]
	age^ += 1 // want
}

checked :: proc(items: []Item) -> int {
	item := find(items, 3)
	if item == nil {
		return 0
	}
	return item.id
}

checked_inside :: proc(items: []Item) -> int {
	if item := find(items, 3); item != nil {
		return item.id
	}
	return 0
}

checked_first :: proc(items: []Item) -> bool {
	item := find(items, 3)
	return item != nil && item.id == 3
}

asserted :: proc(items: []Item) -> int {
	item := find(items, 3)
	assert(item != nil)
	return item.id
}

looped :: proc(items: []Item) {
	for item := find(items, 3); item != nil; item = find(items, item.id + 1) {
		item.tags[0] += 1
	}
}

with_flag :: proc(items: []Item) -> int {
	item, ok := lookup(items, 3)
	return ok ? item.id : 0
}

passed_on :: proc(items: []Item) {
	item := find(items, 3)
	fmt.println(item)
}

given_another :: proc(items: []Item) -> int {
	item := find(items, 3)
	item = &items[0]
	return item.id
}

through :: proc(items: []Item) -> int {
	return last(&items[0]).id
}

created :: proc() -> int {
	item := create(Item)
	defer free(item)
	return item.id
}

map_checked :: proc(ages: ^map[string]int) {
	if "bo" in ages {
		age := &ages["bo"]
		age^ += 1
	}
}

map_filled :: proc(ages: ^map[string]int) {
	ages["bo"] = 1
	age := &ages["bo"]
	age^ += 1
}

map_looped :: proc(ages: ^map[string]int) {
	for name in ages {
		age := &ages[name]
		age^ += 1
	}
}

map_flag :: proc(ages: ^map[string]int) {
	age, ok := &ages["bo"]
	if ok {
		age^ += 1
	}
}

of_array :: proc(items: []Item) -> int {
	item := &items[2]
	return item.id
}

accepted :: proc(items: []Item) -> int {
	item := find(items, 3)
	// lint:ignore nil: 3 is always there
	return item.id
}
