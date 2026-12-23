// caught: run
// says: Invalid type assertion
// Asserts the wrong variant of a union.
package bug

import "core:fmt"

Value :: union {
	int,
	string,
}

main :: proc() {
	v: Value = 5
	fmt.println(v.(string))
}
