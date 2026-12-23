// caught: none
// Casts an int to u8 and loses its high bits.
package bug

import "core:fmt"
import "core:os"

main :: proc() {
	total := 299 + len(os.args)
	fmt.println(u8(total))
}
