// caught: run
// says: out of range
// Indexes past the end of a slice.
package bug

import "core:fmt"
import "core:os"

main :: proc() {
	items := []int{1, 2, 3}
	fmt.println(items[len(os.args) + 5])
}
