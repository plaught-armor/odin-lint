package odin_lint

import "core:crypto/hash"
import "core:encoding/hex"
import "core:fmt"
import "core:os"
import "core:path/filepath"
import "core:strings"
import "core:time"

/*
Answers of the solver are kept, so that after an edit only what the edit touched is asked again. An answer belongs to
the whole text that was sent and to the solver that got it. They share a fixed number of files, so nothing has to be
cleaned up: a newer answer takes the place of an older one.
*/

ANSWER_FILES :: 16384
SURE_WITHIN :: 25 * time.Second // a solver that ran longer may have been stopped by the clock, and could do better next time

// What the solver is asked, in one line.
answer_key :: proc(all: ^Prove, script: string, pass: Pass) -> string {
	about := fmt.aprintf("%s %v %d\n%s", all.solver_id, pass, MOST_MILLISECONDS, script)
	digest := hash.hash_string(.SHA256, about)
	return string(hex.encode(digest))
}

// The solver and when it was last changed.
solver_id :: proc(solver: string) -> string {
	info, err := os.stat(solver, context.allocator)
	return err != nil ? solver : fmt.aprintf("%s %d %v", solver, info.size, info.modification_time)
}

@(private = "file")
kept_path :: proc(all: ^Prove, key: string) -> string {
	number := 0
	for digit in key[:8] {
		number = number * 16 + strings.index_rune("0123456789abcdef", digit)
	}
	return fmt.aprintf("%s/%d", all.answers, number % ANSWER_FILES)
}

known_answer :: proc(all: ^Prove, key: string) -> (said: string, known: bool) {
	kept, err := os.read_entire_file(kept_path(all, key), context.allocator)
	if err != nil {
		return "", false
	}
	head, _, rest := strings.partition(string(kept), "\n")
	return rest, head == key
}

// Not being able to keep an answer only costs time.
keep_answer :: proc(all: ^Prove, i: int, key, said: string) {
	if strings.contains(said, "timeout") {
		return
	}
	part := fmt.tprintf("%s/%d.keep", all.folder, i)
	if os.write_entire_file(part, strings.concatenate({key, "\n", said})) == nil {
		_ = os.rename(part, kept_path(all, key)) // in one step, so nobody reads half of it
	}
}

// The folder for the answers of all runs, next to that of this run.
make_answers :: proc(all: ^Prove) {
	all.answers = fmt.aprintf("%s/answers", filepath.dir(all.folder))
	if err := os.make_directory(all.answers); err != nil && !os.exists(all.answers) {
		fail("cannot make the folder", all.answers, err)
	}
}
