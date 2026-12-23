package shared

import "base:intrinsics"
import "core:sync"
import "core:sync/chan"
import "core:thread"
import "core:time"

State :: struct {
	mutex:  sync.Mutex,
	work:   sync.Sema,
	done:   sync.Sema,
	count:  int,
	total:  int,
	stop:   bool,
	ready:  bool,
	items:  [dynamic]int,
	slots:  [4]int,
	thread: ^thread.Thread,
}

consume :: proc(n: int) {}

// --- found ---

frames: int

count_frames :: proc() {
	for _ in 0 ..< 100 {
		frames += 1
	}
}

global_written_by_both :: proc() {
	t := thread.create_and_start(count_frames)
	frames = 0 // want
	thread.join(t)
	thread.destroy(t)
}

quit: bool

run_until_quit :: proc() {
	for !quit {}
}

plain_stop_flag :: proc() {
	t := thread.create_and_start(run_until_quit)
	quit = true // want `quit` is written here
	thread.destroy(t)
}

fill :: proc(s: ^State) {
	s.total = 5 // want
}

read_before_join :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, fill)
	consume(s.total)
	thread.destroy(t)
}

work_raw :: proc(data: rawptr) {
	s := (^State)(data)
	consume(s.count)
}

through_rawptr :: proc() {
	s: State
	t := thread.create_and_start_with_data(&s, work_raw)
	s.count = 1 // want
	thread.destroy(t)
}

work_thread_data :: proc(t: ^thread.Thread) {
	s := cast(^State)t.data
	s.ready = true // want
}

through_thread_data :: proc() {
	s := new(State)
	t := thread.create(work_thread_data)
	t.data = s
	thread.start(t)
	for !s.ready {}
	thread.destroy(t)
	free(s)
}

add_locked :: proc(s: ^State) {
	sync.lock(&s.mutex)
	s.count += 1
	sync.unlock(&s.mutex)
}

lock_on_one_side :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, add_locked)
	s.count = 0 // want
	thread.destroy(t)
}

add_atomic :: proc(s: ^State) {
	sync.atomic_add(&s.count, 1)
}

atomic_on_one_side :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, add_atomic)
	s.count = 0 // want
	thread.destroy(t)
}

helper_reads :: proc(s: ^State) {
	consume(s.total)
}

calls_helper :: proc(s: ^State) {
	helper_reads(s)
}

helper_writes :: proc(s: ^State) {
	s.total = 9 // want
}

in_called_procedures :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, calls_helper)
	helper_writes(&s)
	thread.destroy(t)
}

read_items :: proc(s: ^State) {
	consume(len(s.items))
}

append_while_read :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, read_items)
	append(&s.items, 1) // want
	thread.destroy(t)
}

total_work: int

add_to_total :: proc() {
	total_work += 1 // want
}

several_of_one :: proc() {
	threads: [4]^thread.Thread
	for &t in threads {
		t = thread.create_and_start(add_to_total)
	}
	for t in threads {
		thread.destroy(t)
	}
}

read_until_stopped :: proc(s: ^State) {
	for !sync.atomic_load(&s.stop) {
		consume(s.count)
	}
}

written_before_the_stop_flag :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, read_until_stopped)
	s.count = 3 // want
	sync.atomic_store(&s.stop, true)
	thread.destroy(t)
}

nobody_joins :: proc(s: ^State) {
	thread.run_with_poly_data(s, helper_reads)
	s.total = 1 // want
}

add_task_item :: proc(task: thread.Task) {
	s := (^State)(task.data)
	s.total += 1
}

pool_without_wait :: proc() {
	s: State
	pool: thread.Pool
	thread.pool_init(&pool, context.allocator, 2)
	defer thread.pool_destroy(&pool)
	thread.pool_start(&pool)
	thread.pool_add_task(&pool, context.allocator, add_task_item, &s)
	s.total = 0 // want
	thread.pool_finish(&pool)
}

Reader :: struct {
	stop, ready: bool,
	worker:      ^thread.Thread,
}

keep_reading :: proc(s: ^Reader) {
	for !sync.atomic_load(&s.stop) {
		if s.ready {
			consume(1)
		}
	}
}

start_reader :: proc(s: ^Reader) {
	s.worker = thread.create_and_start_with_poly_data(s, keep_reading)
}

written_before_the_join_elsewhere :: proc(s: ^Reader) {
	s.ready = false // want
	sync.atomic_store(&s.stop, true)
	thread.destroy(s.worker)
}

read_locked :: proc(s: ^State) {
	sync.lock(&s.mutex)
	consume(s.count)
	sync.unlock(&s.mutex)
}

unlocked_too_early :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, read_locked)
	sync.lock(&s.mutex)
	s.count = 1
	sync.unlock(&s.mutex)
	s.count = 2 // want
	thread.destroy(t)
}

wait_then_report :: proc(s: ^State) {
	time.sleep(time.Duration(5)) // a conversion, not a call that could order anything
	s.total = 5 // want
	time.sleep(time.Duration(5))
}

slept_instead_of_joining :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, wait_then_report)
	time.sleep(time.Second)
	consume(s.total)
	thread.destroy(t)
}

first_mark: int
write_mark :: proc() {first_mark = 1} // want
read_mark :: proc() {consume(first_mark)}

two_threads_together :: proc() {
	a := thread.create_and_start(write_mark)
	b := thread.create_and_start(read_mark)
	thread.join_multiple(a, b)
	thread.destroy(a)
	thread.destroy(b)
}

// --- correct ---

written_before_start :: proc() {
	s: State
	s.count = 1
	t := thread.create_and_start_with_poly_data(&s, helper_reads)
	thread.destroy(t)
}

read_after_join :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, fill_quietly)
	thread.join(t)
	consume(s.total)
	thread.destroy(t)
}

fill_quietly :: proc(s: ^State) {
	s.total = 5
}

written_before_start_by_hand :: proc() {
	s: State
	t := thread.create(read_thread_data)
	s.count = 3
	t.data = &s
	s.count = 4
	thread.start(t)
	thread.destroy(t)
}

read_thread_data :: proc(t: ^thread.Thread) {
	s := cast(^State)t.data
	consume(s.count)
}

locked_on_both_sides :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, add_guarded)
	if sync.guard(&s.mutex) {
		s.count = 0
	}
	{
		sync.guard(&s.mutex)
		consume(s.count)
	}
	sync.lock(&s.mutex)
	defer sync.unlock(&s.mutex)
	s.count = 2
}

add_guarded :: proc(s: ^State) {
	sync.guard(&s.mutex)
	add_quietly(s)
}

add_quietly :: proc(s: ^State) {
	s.count += 1
}

atomic_on_both_sides :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, stop_quietly)
	intrinsics.atomic_store(&s.stop, true)
	thread.destroy(t)
}

stop_quietly :: proc(s: ^State) {
	for !sync.atomic_load(&s.stop) {}
}

handed_over_by_semaphore :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, serve)
	for i in 0 ..< 3 {
		s.count = i
		sync.post(&s.work)
		sync.wait(&s.done)
		consume(s.total)
	}
	thread.destroy(t)
}

serve :: proc(s: ^State) {
	for _ in 0 ..< 3 {
		sync.wait(&s.work)
		s.total = s.count * 2
		sync.post(&s.done)
	}
}

published_by_a_flag :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, publish)
	for !sync.atomic_load(&s.ready) {}
	consume(s.total)
	thread.destroy(t)
}

publish :: proc(s: ^State) {
	s.total = 7
	sync.atomic_store(&s.ready, true)
}

published_under_a_lock :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, publish_locked)
	for {
		sync.lock(&s.mutex)
		ready := s.ready
		sync.unlock(&s.mutex)
		if ready {
			break
		}
	}
	consume(s.total)
	thread.destroy(t)
}

publish_locked :: proc(s: ^State) {
	s.total = 7
	sync.lock(&s.mutex)
	s.ready = true
	sync.unlock(&s.mutex)
}

received_from_a_channel :: proc(c: chan.Chan(int)) {
	s: State
	t := thread.create_and_start_with_poly_data2(&s, c, send_when_filled)
	_, _ = chan.recv(c)
	consume(s.total)
	thread.destroy(t)
}

send_when_filled :: proc(s: ^State, c: chan.Chan(int)) {
	s.total = 1
	chan.send(c, 1)
}

@(thread_local)
scratch: int

use_scratch :: proc() {
	scratch += 1
}

thread_local_data :: proc() {
	t := thread.create_and_start(use_scratch)
	scratch = 0
	thread.destroy(t)
}

different_fields :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, fill_quietly)
	s.count = 1
	thread.destroy(t)
}

one_slot_each :: proc() {
	s: State
	threads: [4]^thread.Thread
	for &t, i in threads {
		t = thread.create_and_start_with_poly_data2(&s, i, fill_slot)
	}
	thread.join_multiple(..threads[:])
	consume(s.slots[0])
}

fill_slot :: proc(s: ^State, index: int) {
	s.slots[index] = index
	if index == 0 {
		s.total += 1
	}
}

own_data_each :: proc() {
	for i in 0 ..< 4 {
		s := new(State)
		s.count = i
		thread.run_with_poly_data(s, add_quietly)
	}
}

one_element_each :: proc(states: []State) {
	for &s in states {
		s.count = 1
		s.thread = thread.create_and_start_with_poly_data(&s, helper_reads_count)
	}
	for &s in states {
		thread.destroy(s.thread)
		consume(s.count)
	}
}

helper_reads_count :: proc(s: ^State) {
	consume(s.count)
}

ran_in_line_when_it_could_not_start :: proc() {
	s: State
	t := thread.create_and_start_with_poly_data(&s, fill_quietly)
	if t == nil {
		s.total = 5
		return
	}
	thread.destroy(t)
}

threaded_or_not :: proc(threaded: bool) {
	s: State
	t: ^thread.Thread
	if threaded {
		t = thread.create_and_start_with_poly_data(&s, fill_quietly)
	}
	if !threaded {
		s.total = 5
	}
	if threaded {
		thread.destroy(t)
	}
	consume(s.total)
}

joined_by_defer :: proc() -> int {
	s: State
	{
		t := thread.create_and_start_with_poly_data(&s, fill_quietly)
		defer thread.destroy(t)
	}
	return s.total
}

joined_by_a_helper :: proc() {
	s: State
	start_filler(&s)
	stop_filler(&s)
	consume(s.total)
}

start_filler :: proc(s: ^State) {
	s.thread = thread.create_and_start_with_poly_data(s, fill_quietly)
}

stop_filler :: proc(s: ^State) {
	if s.thread == nil {
		return
	}
	thread.destroy(s.thread)
	s.thread = nil
	s.total = 0
}

pool_joined :: proc() {
	s: State
	pool: thread.Pool
	thread.pool_init(&pool, context.allocator, 2)
	defer thread.pool_destroy(&pool)
	thread.pool_add_task(&pool, context.allocator, task_quietly, &s)
	s.total = 3
	thread.pool_start(&pool)
	thread.pool_finish(&pool)
	consume(s.total)
}

task_quietly :: proc(task: thread.Task) {
	s := (^State)(task.data)
	s.total = 1
}
