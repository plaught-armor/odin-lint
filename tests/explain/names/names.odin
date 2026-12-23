package names

import "core:math"
import "core:os"
import "core:strings"
import "core:testing"

main :: proc() {
	_ = strings.cut_prefix("ab", "a") // want: trim_prefix :: proc(
	_ = strings.remove_suffix("ab", "b") // want: trim_suffix :: proc(
	_ = strings.parse_int("12") // want: strconv.parse_int :: proc(
	_ = strings.seperate("a") // want: nothing like seperate
	_ = math.is_finite(1.0) // want: is_inf
	e: os.Errno // want: from "core:os": Error
	fmt.println("hi") // want: import "core:fmt"
	x := slice.contains([]int{1}, 1) // want: import "core:slice"
	cube_volme(3) // want: cube_volume :: proc(side: int) -> int
	trim_space(" a") // want: strings.trim_space :: proc(
}

@(test)
fails :: proc(t: ^testing.T) {
	testing.errorf(t, "no %d", 1) // want: expectf :: proc(
	testing.logf(t, "no %d", 1) // want: infof :: proc(
}

cube_volume :: proc(side: int) -> int {
	return side * side * side
}
