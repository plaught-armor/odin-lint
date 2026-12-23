// caught: lint
// says: `find` has a `return nil`
// Dereferences a lookup result without checking for nil.
package bug

import "core:fmt"

find :: proc(items: []int, want: int) -> ^int {
	for &item in items {
		if item == want do return &item
	}
	return nil
}

main :: proc() {
	items := [3]int{1, 2, 3}
	found := find(items[:], 9)^ + 1 // printing `p^` alone shows <nil> and reads nothing
	fmt.println(found)
}
