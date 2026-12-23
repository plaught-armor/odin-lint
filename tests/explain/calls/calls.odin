package calls

import "core:os"
import "core:strconv"
import "core:strings"

add :: proc(a, b: int, scale: f32 = 1) -> (sum: int, ok: bool) {
	return a + b, true
}

main :: proc() {
	_ = strings.split("a,b") // want: split :: proc(s, sep: string, allocator := context.allocator)
	n := add(1, 2) // want: add :: proc(a, b: int, scale: f32 = 1) -> (sum: int, ok: bool)
	_, _ = add("one", 2) // want: add :: proc(a, b: int
	_, _ = add(1, 2, 3, 4) // want: add :: proc(a, b: int
	v := strconv.parse_int("12") + 1 // want: parse_int :: proc(s: string
	data := os.read_entire_file("x", context.allocator) // want: read_entire_file_from_path :: proc(
	s := "a"
	s2 := s + "b" // want: strings.concatenate
}
