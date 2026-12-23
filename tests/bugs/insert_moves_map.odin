// caught: lint
// says: [stale]
// Keeps a pointer into a map across inserts that move it.
package bug

main :: proc() {
	items: map[int]int
	defer delete(items)
	items[0] = 1
	first := &items[0]
	for i in 1 ..< 1000 do items[i] = i
	first^ = 2
}
