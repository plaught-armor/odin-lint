// caught: check
// says: refers to the stack memory
// Returns a slice of a local array.
package bug

make_view :: proc() -> []int {
	buf: [4]int
	return buf[:]
}

main :: proc() {
	view := make_view()
	view[0] = 1
}
