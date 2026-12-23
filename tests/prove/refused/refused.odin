// Code that the prover does not know. It has to say so on the line marked `want`, and must never call it proved.
package refused

import "core:slice"

// ensures: result ==> len(s) > 0
elsewhere :: proc(s: []int) -> bool {
	return slice.contains(s, 0) // want
}

// ensures: result == m[1]
from_map :: proc(m: map[int]int) -> int {
	return m[1] // want
}

// prove
bits_of :: proc(x: f32) -> u32 {
	return transmute(u32)x // want
}

Shape :: union {
	int,
	f32,
}

// ensures: result >= 0
of_union :: proc(s: Shape) -> int {
	switch v in s { // want
	case int:
		return abs(v)
	case f32:
		return 0
	}
	return 1
}

// ensures: result == 1
through :: proc(callback: proc() -> int) -> int {
	return callback() // want
}

// ensures: result == 2
last_first :: proc(kind: int) -> int {
	left, result := 0, 0
	switch kind {
	case 0:
		defer left = 3
		fallthrough // want
	case:
		result = 2
	}
	return result
}

Part :: struct {
	x: int,
}

Whole :: struct {
	part: Part,
	next: ^Whole,
}

Holder :: struct {
	kept: ^Part,
}

the_whole: Whole
the_holder: Holder

touch_both :: proc(p: ^Part, w: ^Whole) {
	p.x = 1
	w.part.x = 2
}

touch_global :: proc(p: ^Part) {
	the_whole.part.x = 2
	p.x = 1
}

touch_global_below :: proc(p: ^Part) {
	touch_global(p)
}

same_back :: proc(p: ^Part) -> ^Part {
	return p
}

keep :: proc(p: ^Part) {
	the_holder.kept = p
}

keep_in :: proc(p: ^Part, h: ^Holder) {
	h.kept = p
}

// ensures: w.part.x == 1
sees_the_whole :: proc(w: ^Whole) {
	touch_both(&w.part, w) // want
}

// ensures: w.part.x == 1
sees_the_global :: proc(w: ^Whole) {
	touch_global_below(&w.part) // want
}

// ensures: w.part.x == old(w.part.x)
gives_back :: proc(w: ^Whole) {
	p := same_back(&w.part) // want
	p.x = 1
}

// ensures: w.part.x == old(w.part.x)
kept :: proc(w: ^Whole) {
	keep(&w.part) // want
	the_holder.kept.x = 1
}

// ensures: w.part.x == old(w.part.x)
kept_in :: proc(w: ^Whole, h: ^Holder) {
	keep_in(&w.part, h) // want
	h.kept.x = 1
}

// ensures: w.part.x == old(w.part.x)
name_set_again :: proc(w: ^Whole, other: ^Part) {
	p := &w.part // want
	p = other
	p.x = 1
}

// ensures: result != nil
name_returned :: proc(w: ^Whole) -> ^Part {
	p := &w.part // want
	return p
}

// ensures: w.part.x == old(w.part.x)
name_kept :: proc(w: ^Whole) {
	p := &w.part // want
	the_holder.kept = p
	the_holder.kept.x = 1
}

// ensures: w.part.x == 1
name_sees_the_whole :: proc(w: ^Whole) {
	p := &w.part
	touch_both(p, w) // want
}

// ensures: w.part.x == old(w.part.x)
address_of_name :: proc(w: ^Whole) {
	p := &w.part // want
	pp := &p
	pp^.x = 1
}
