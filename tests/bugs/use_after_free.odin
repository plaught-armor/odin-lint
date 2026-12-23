// caught: lint
// says: [freed]
// Writes through a pointer after freeing it.
package bug

main :: proc() {
	p := new(int)
	free(p)
	p^ = 1
}
