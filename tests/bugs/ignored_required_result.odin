// caught: check
// says: results must be handled
// Drops a result marked @(require_results).
package bug

@(require_results)
save :: proc() -> bool {
	return false
}

main :: proc() {
	save()
}
