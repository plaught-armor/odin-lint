// Ordinary code that has to pass without a mark.
package clean

import "core:fmt"
import "core:math"
import "core:math/linalg"
import "core:slice"
import "core:strings"

Vec :: [3]f32

Shot :: struct {
	from, dir: Vec,
	name:      string, // static
	hits:      int,
}

Pool :: struct {
	shots: [dynamic]Shot,
	free:  [dynamic]int,
	index: map[u64]int,
	bits:  []u64,
	next:  ^Pool,
}

@(rodata)
TABLE := [4]f32{1, 2, 3, 4}

Error :: enum {
	None,
	Full,
}

pool_init :: proc(p: ^Pool, count: int) {
	p.bits = make([]u64, count)
	reserve(&p.shots, count)
}

pool_destroy :: proc(p: ^Pool) {
	delete(p.shots)
	delete(p.free)
	delete(p.index)
	delete(p.bits)
	p^ = {}
}

pool_add :: proc(p: ^Pool, shot: Shot) -> (index: int, err: Error) {
	if len(p.shots) > 100 {
		return -1, .Full
	}
	if len(p.free) > 0 {
		index = pop(&p.free)
		p.shots[index] = shot
		return
	}
	append(&p.shots, shot)
	return len(p.shots) - 1, nil
}

pool_shot :: proc(p: ^Pool, index: int) -> ^Shot {
	if index < 0 || index >= len(p.shots) {
		return nil
	}
	return &p.shots[index]
}

pool_step :: proc(p: ^Pool, dt: f32) {
	for &shot, i in p.shots {
		shot.from += shot.dir * dt * TABLE[i % len(TABLE)]
		if math.abs(shot.from.x) > 10 {
			shot.hits += 1
		}
	}
	for i := len(p.shots) - 1; i >= 0; i -= 1 {
		if p.shots[i].hits > 3 {
			unordered_remove(&p.shots, i)
		}
	}
}

use_pool :: proc() -> int {
	p: Pool
	pool_init(&p, 8)
	defer pool_destroy(&p)
	index, err := pool_add(&p, {name = "first", dir = {1, 0, 0}})
	if err != nil {
		return 0
	}
	shot := pool_shot(&p, index)
	shot.hits += 1
	pool_add(&p, {name = "second"})
	shot = pool_shot(&p, index)
	pool_step(&p, 0.1)
	p.index[4] = shot_total(p.shots[:])
	value, ok := p.index[4]
	return value if ok else 0
}

shot_total :: proc(shots: []Shot) -> (total: int) {
	for s in shots {
		total += s.hits
	}
	return
}

load :: proc(count: int) -> (data: []u8, ok: bool) {
	if count == 0 {
		return nil, false
	}
	buffer := make([]u8, count)
	for &b, i in buffer {
		b = u8(i & 0xff)
	}
	return buffer, true
}

use_load :: proc() -> int {
	data, ok := load(12)
	if !ok {
		return 0
	}
	defer delete(data)
	head := data[:4]
	copy(head, data[4:8])
	total := 0
	for b in head {
		total += int(b)
	}
	return total
}

text :: proc(count: int) -> string {
	b := strings.builder_make()
	for i in 0 ..< count {
		fmt.sbprintf(&b, "%d,", i)
	}
	strings.write_byte(&b, '.')
	out := strings.clone(strings.to_string(b))
	strings.builder_destroy(&b)
	return out
}

use_text :: proc() -> int {
	t := text(3)
	defer delete(t)
	cut := strings.trim_space(t)
	fmt.println(cut)
	return len(cut)
}

Node :: struct {
	left, right: ^Node,
	value:       int,
}

tree_add :: proc(n: ^Node, value: int) {
	if value < n.value {
		if n.left == nil {
			n.left = new(Node)
			n.left.value = value
		} else {
			tree_add(n.left, value)
		}
		return
	}
	if n.right == nil {
		n.right = new_clone(Node{value = value})
	} else {
		tree_add(n.right, value)
	}
}

tree_sum :: proc(n: ^Node) -> int {
	if n == nil {
		return 0
	}
	return n.value + tree_sum(n.left) + tree_sum(n.right)
}

tree_free :: proc(n: ^Node) {
	if n == nil {
		return
	}
	tree_free(n.left)
	tree_free(n.right)
	free(n)
}

use_tree :: proc() -> int {
	root := new(Node)
	defer tree_free(root)
	for v in ([?]int{4, 2, 7}) {
		tree_add(root, v)
	}
	at := root
	for at.left != nil {
		at = at.left
	}
	return tree_sum(root) + at.value
}

names_free :: proc(names: [dynamic]string) {
	for n in names {
		delete(n)
	}
	delete(names)
}

use_names :: proc() -> int {
	names: [dynamic]string
	defer names_free(names)
	for i in 0 ..< 4 {
		append(&names, fmt.aprintf("name %d", i))
	}
	return len(names[0])
}

grow :: proc(old: []int, by: int) -> []int {
	out := make([]int, len(old) + by)
	copy(out, old)
	delete(old)
	return out
}

use_grow :: proc() -> int {
	list := make([]int, 2)
	list = grow(list, 2)
	list = grow(list, 4)
	defer delete(list)
	slice.sort(list)
	return len(list)
}

largest :: proc(values: []f32) -> (best: f32, at: int) {
	outer: for v, i in values {
		switch {
		case v != v:
			continue outer
		case v > best:
			best, at = v, i
		case v > 100:
			break outer
		}
	}
	return
}

Shape :: union {
	Circle,
	Box,
}
Circle :: struct {
	r: f32,
}
Box :: struct {
	size: Vec,
}

area :: proc(s: Shape) -> f32 {
	switch v in s {
	case Circle:
		return v.r * v.r * math.PI
	case Box:
		return v.size.x * v.size.y
	}
	return 0
}

per_frame :: proc() {
	line := fmt.tprintf("%d", 4)
	fmt.println(line, len(line))
	free_all(context.temp_allocator)
}

Trail :: struct {
	from, to: [8]Vec,
	n:        int,
}

// The first return gives back results that nothing set.
trail_ends :: proc(t: ^Trail, dt: f32) -> (from, to: []Vec) {
	if dt <= 0 {return}
	return t.from[:t.n], t.to[:t.n]
}

flatness :: proc(m: matrix[3, 3]f32, v: Vec) -> f32 {
	if v == {} {return 0}
	return abs(linalg.determinant(m))
}
