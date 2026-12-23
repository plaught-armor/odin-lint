// caught: vet
// says: before anything is stored
// Reads a variable declared with --- before storing to it.
package bug

import "core:fmt"

main :: proc() {
	x: int = ---
	fmt.println(x)
}
