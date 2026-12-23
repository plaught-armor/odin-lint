// caught: lint
// says: [ignored]
// Drops an error whose procedure lacks @(require_results).
package bug

Error :: enum {
	None,
	Disk_Full,
}

save :: proc() -> Error {
	return .Disk_Full
}

main :: proc() {
	save()
}
