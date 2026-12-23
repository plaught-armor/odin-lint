// caught: lint
// says: [stale]
// Keeps a pointer into a dynamic array across an append that moves it.
package bug

main :: proc() {
	items: [dynamic]int
	defer delete(items)
	append(&items, 1)
	first := &items[0]
	for i in 0 ..< 1000 do append(&items, i)
	first^ = 2
}
