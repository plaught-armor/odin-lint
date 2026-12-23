package ignored

import "core:fmt"
import "core:os"
import "core:slice"
import "core:strings"
import "core:sync"
import "core:sys/linux"
import "core:testing"

Load_Error :: enum {
	None,
	Missing,
}

Status :: enum {
	Fine,
	Broken,
}

Outcome :: enum {
	Fine,
	Broken,
}

Store :: struct {
	save: proc() -> Load_Error,
	hook: proc() -> bool,
}

load :: proc() -> Load_Error {return .None}
read :: proc() -> (int, Load_Error) {return 0, .None}
find :: proc() -> (value: int, found: bool) {return 0, false}
pair :: proc() -> (int, bool) {return 0, false}
try :: proc() -> (ok: bool) {return true}
send :: proc() -> (sent_ok: b32) {return true}
step :: proc() -> Status {return .Fine}
poll :: proc() -> Outcome {return .Fine}
parse :: proc() -> (n: int, err: string) {return 0, ""}
empty :: proc() -> bool {return false}
tidy :: proc() -> (text: string, was_allocation: bool) {return "", false}
fit :: proc() -> (at: int, error: f32) {return 0, 0}
lookup :: proc(i: int) -> (v: int, ok: bool) #optional_ok {return i, true}
count :: proc() -> (int, int) {return 0, 0}
intern :: proc() -> (bits: u64, stored: bool) {return 0, false}
quantise :: proc() -> (k: u32, clamped: bool) {return 0, false}
walk :: proc() -> (at: int, has_more: bool) {return 0, false}

uses_status :: proc() -> Status {
	step() or_return // makes `Status` a failure type for the statements below
	return .Fine
}

statements :: proc(s: Store) {
	load() // want
	read() // want
	find() // want
	pair() // want
	try() // want
	send() // want
	step() // want
	parse() // want
	s.save() // want
}

deferred :: proc() {
	defer load() // want
	defer {
		try() // want
	}
}

blanks :: proc(s: Store) {
	_ = load() // want

	a, _ := read() // want
	b: int
	b, _ = find()

	_ = try()
	x := 1 // a comment about x, not about the next line
	_ = s.save() // want
	c, _ := pair()
	_, _ = a, c
}

library :: proc(f: ^os.File) {
	os.write_string(f, "x") // want
	os.close(f) // want
	_ = os.remove("x") // want
}

quiet_library :: proc(f: ^os.File, m: ^sync.Mutex, b: ^strings.Builder, table: map[int]int) {
	list: [dynamic]int
	defer delete(list)
	defer os.close(f)
	defer os.remove("x")
	defer {
		_ = os.close(f)
	}
	append(&list, 1)
	reserve(&list, 8)
	free_all(context.temp_allocator)
	fmt.println("x")
	strings.write_string(b, "x")
	strings.write_byte(b, 'x')
	os.write_string(os.stderr, "x")
	sync.lock(m)
	sync.unlock(m)
	linux.munmap(nil, 0)
	keys, _ := slice.map_keys(table)
	delete(keys)
}

quiet_answers :: proc(s: Store, table: map[int]int, value: any) {
	empty()
	s.hook()
	_ = empty()
	tidy()
	_, _ = tidy()
	text, _ := tidy()
	at, _ := fit()
	_ = poll()
	poll()
	lookup(1)
	intern()
	k, _ := quantise()
	w, _ := walk()
	_, _ = k, w
	v := lookup(2)
	n, _ := count()
	m, _ := table[1]
	i, _ := value.(int)
	_, _, _, _, _ = text, at, v, n, m
	_ = i
}

quiet_checked :: proc() -> Load_Error {
	load() or_return
	_ = read() or_else 0
	if load() != .None {
		return .Missing
	}
	if _, found := find(); found {
		return .None
	}
	n, err := read()
	_, _ = n, err
	return load()
}

quiet_reasons :: proc() {
	_ = load() // a missing file means defaults
	// Best effort, the next run tries again.
	_ = load()

	// Both are only warnings.
	_ = load()
	_ = try()

	/* The count alone is wanted. */
	a, _ := read()
	b, _ := find() // zero is right when absent
	_, _ = a, b
	load() // lint:ignore ignored: fire and forget
}

@(test)
quiet_in_tests :: proc(t: ^testing.T) {
	a, _ := read()
	_ = load()
	_ = a
}

still_loud_in_tests :: proc() {
	load() // want
}
