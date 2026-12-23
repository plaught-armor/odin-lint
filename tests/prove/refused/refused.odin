// Code that the prover does not know. It has to say so on the line marked `want`, and must never call it proved.
package refused

import "core:slice"

// ensures: result ==> len(s) > 0
elsewhere :: proc(s: []int) -> bool {
	return slice.contains(s, 0) // want
}

// ensures: result == m[1]
from_map :: proc(m: map[int]int) -> int {
	return m[1] // want
}

// prove
bits_of :: proc(x: f32) -> u32 {
	return transmute(u32)x // want
}

Shape :: union {
	int,
	f32,
}

// ensures: result >= 0
of_union :: proc(s: Shape) -> int {
	switch v in s { // want
	case int:
		return abs(v)
	case f32:
		return 0
	}
	return 1
}

// ensures: result == 1
through :: proc(callback: proc() -> int) -> int {
	return callback() // want
}

// ensures: result == 2
last_first :: proc(kind: int) -> int {
	left, result := 0, 0
	switch kind {
	case 0:
		defer left = 3
		fallthrough // want
	case:
		result = 2
	}
	return result
}
