// caught: lint
// says: [stale]
// Uses a temporary string after free_all.
package bug

import "core:fmt"

main :: proc() {
	name := fmt.tprintf("player %d", 1)
	free_all(context.temp_allocator)
	other := fmt.tprintf("zombie %d", 2)
	fmt.println(name, other)
}
