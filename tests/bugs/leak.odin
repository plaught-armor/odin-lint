// caught: asan
// says: detected memory leaks
// Never frees an allocation.
package bug

import "core:fmt"

count :: proc(n: int) -> int {
	items := make([]int, n)
	return len(items)
}

main :: proc() {
	fmt.println(count(8))
}
