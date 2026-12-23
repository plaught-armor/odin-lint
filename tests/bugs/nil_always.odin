// caught: vet
// says: always nil here
// Dereferences a pointer that is nil on every path.
package bug

import "core:fmt"

main :: proc() {
	p: ^int
	fmt.println(p^)
}
