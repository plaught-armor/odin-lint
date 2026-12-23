// caught: lint
// says: [freed]
// Frees the same pointer twice.
package bug

main :: proc() {
	p := new(int)
	q := p
	free(p)
	free(q)
}
