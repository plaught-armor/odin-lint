/*
What `checked.sh` puts in place of `+`, `-`, `*` and casts to integers: the same result, or a panic when the result does
not fit. Rust debug builds do so for arithmetic; the check on casts goes further than Rust. Types that are not integers
pass through unchanged.
*/
package odin_lint_checked

import "base:intrinsics"
import "base:runtime"

add :: #force_inline proc "contextless" (a, b: $T, loc := #caller_location) -> T {
	when intrinsics.type_is_integer(T) {
		result, overflow := intrinsics.overflow_add(a, b)
		if overflow {
			lost(a, "+", b, typeid_of(T), loc)
		}
		return result
	} else {
		return a + b
	}
}

sub :: #force_inline proc "contextless" (a, b: $T, loc := #caller_location) -> T {
	when intrinsics.type_is_integer(T) {
		result, overflow := intrinsics.overflow_sub(a, b)
		if overflow {
			lost(a, "-", b, typeid_of(T), loc)
		}
		return result
	} else {
		return a - b
	}
}

mul :: #force_inline proc "contextless" (a, b: $T, loc := #caller_location) -> T {
	when intrinsics.type_is_integer(T) {
		result, overflow := intrinsics.overflow_mul(a, b)
		if overflow {
			lost(a, "*", b, typeid_of(T), loc)
		}
		return result
	} else {
		return a * b
	}
}

// `D(v)`. A signed integer must fit when `D` is smaller. A cast to the same size or a larger one, or from an unsigned
// integer, passes: it is how code takes bits, as in `u8(word >> 8)` and `i16(sample)`. A float loses its fraction, as
// always, but must lie in the range of `D`.
to :: #force_inline proc "contextless" ($D: typeid, v: $S, loc := #caller_location) -> D {
	when intrinsics.type_is_integer(S) {
		result := D(v)
		when intrinsics.type_is_unsigned(S) || size_of(S) <= size_of(D) {
			return result
		}
		if S(result) != v || (result < 0) != (v < 0) {
			m := start(loc)
			put_integer(&m, v)
			finish(&m, typeid_of(D))
		}
		return result
	} else when intrinsics.type_is_float(S) {
		// Written so that NaN fails. Adding 1 changes nothing where the limit was already rounded up.
		if !(v < S(max(D)) + 1 && v > S(min(D)) - 1) {
			m := start(loc)
			put(&m, "a float")
			finish(&m, typeid_of(D))
		}
		return D(v)
	} else {
		return D(v)
	}
}

@(private, cold)
lost :: proc "contextless" (a: $T, op: string, b: T, type: typeid, loc: runtime.Source_Code_Location) -> ! {
	m := start(loc)
	put_integer(&m, a)
	put(&m, " ")
	put(&m, op)
	put(&m, " ")
	put_integer(&m, b)
	finish(&m, type)
}

// Written out in one go, so that messages of several threads do not mix.
@(private)
Message :: struct {
	bytes: [1024]byte,
	used:  int,
}

@(private)
put :: proc "contextless" (m: ^Message, text: string) {
	m.used += copy(m.bytes[m.used:], text)
}

@(private)
put_integer :: proc "contextless" (m: ^Message, v: $T) {
	digits: [40]byte
	at := len(digits)
	rest := v
	for _ in 0 ..< len(digits) {
		digit := int(rest % 10)
		at -= 1
		digits[at] = '0' + byte(abs(digit))
		rest /= 10
		if rest == 0 {
			break
		}
	}
	if v < 0 {
		put(m, "-")
	}
	put(m, string(digits[at:]))
}

// The copy that was compiled lies at ROOT followed by the full path of the original.
@(private)
ROOT :: #directory

@(private)
start :: proc "contextless" (loc: runtime.Source_Code_Location) -> (m: Message) {
	here := ROOT
	if here[len(here) - 1] == '/' {
		here = here[:len(here) - 1]
	}
	root := here[:len(here) - len("/odin_lint_checked")]
	path := loc.file_path
	if len(path) > len(root) && path[:len(root)] == root {
		path = path[len(root):]
	}
	put(&m, path)
	put(&m, "(")
	put_integer(&m, loc.line)
	put(&m, ") Overflow: ")
	return
}

@(private)
finish :: proc "contextless" (m: ^Message, type: typeid) -> ! {
	put(m, " does not fit in ")
	put(m, name_of(type))
	put(m, "\n")
	runtime.stderr_write(m.bytes[:m.used])
	runtime.trap()
}

@(private)
name_of :: proc "contextless" (type: typeid) -> string {
	switch type {
	case int:
		return "int"
	case uint:
		return "uint"
	case uintptr:
		return "uintptr"
	case i8:
		return "i8"
	case i16:
		return "i16"
	case i32:
		return "i32"
	case i64:
		return "i64"
	case i128:
		return "i128"
	case u8:
		return "u8"
	case u16:
		return "u16"
	case u32:
		return "u32"
	case u64:
		return "u64"
	case u128:
		return "u128"
	}
	return "its type"
}
