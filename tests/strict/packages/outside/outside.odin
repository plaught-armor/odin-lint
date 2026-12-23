// Imported by app with a `// trusted` mark, so what is wrong here is not reported.
package outside

total :: proc(values: []int) -> int {
	sum: int
	for v in values {
		sum += v
	}
	return sum
}

wrong :: proc() -> int {
	values := make([]int, 4)
	delete(values)
	return values[0]
}
