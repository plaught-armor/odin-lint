// caught: vet
// says: read plainly
// Reads a variable plainly that is stored atomically elsewhere.
package bug

import "core:fmt"
import "core:sync"

ready: bool

publish :: proc() {
	sync.atomic_store(&ready, true)
}

main :: proc() {
	publish()
	fmt.println(ready)
}
