// caught: checked
// says: 255 + 1 does not fit in u8
// Wraps a u8 past 255.
package bug

import "core:fmt"
import "core:os"

main :: proc() {
	health := u8(254 + len(os.args))
	health += 1
	fmt.println(health)
}
