// caught: tsan
// says: data race
// Two threads add to a plain global. The loop is long so that they overlap: the sanitizer
// saw nothing when the first thread was done before the second began.
package bug

import "core:thread"

total: int

work :: proc() {
	for _ in 0 ..< 5_000_000 do total += 1
}

main :: proc() {
	a := thread.create_and_start(work)
	b := thread.create_and_start(work)
	thread.join(a)
	thread.join(b)
	thread.destroy(a)
	thread.destroy(b)
}
