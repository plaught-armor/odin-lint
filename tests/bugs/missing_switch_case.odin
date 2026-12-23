// caught: check
// says: Unhandled switch case: C
// Leaves an enum value out of a switch.
package bug

Kind :: enum {
	A,
	B,
	C,
}

main :: proc() {
	k := Kind.C
	switch k {
	case .A:
	case .B:
	}
}
