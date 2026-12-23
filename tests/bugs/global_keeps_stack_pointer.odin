// caught: vet
// says: may still refer to the stack memory
// Stores a local's address in a global, then uses it after the procedure returned.
package bug

import "core:os"

saved: ^int

@(optimization_mode = "none")
remember :: proc() {
	local := 7
	saved = &local
}

@(optimization_mode = "none")
overwrite :: proc() {
	scratch: [64]int
	for &s in scratch do s = len(os.args) + 100
}

main :: proc() {
	remember()
	overwrite()
	saved^ += 1
}
