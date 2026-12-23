package types

import "core:os"
import "core:strings"

Key :: enum {
	Up,
	Down,
}

Enemy :: struct {
	health:   int, // hit points
	position: [3]f32,
	keys:     map[Key]bool,
}

enemy_hurt :: proc(e: ^Enemy, by: int) {
	e.health -= by
}

take :: proc(a: [4]int) {
	_ = a[:] // want: copy it to a variable first
}

main :: proc() {
	e: Enemy
	e.armour = 1 // want: Enemy fields: health: int, position: [3]f32, keys: map[Key]bool
	e.hurt(2) // want: Odin has no methods, so call enemy_hurt :: proc(e: ^Enemy, by: int)
	k: Key = .Left // want: Key values: Up, Down
	l := []Enemy{e}
	l.health = 2 // want: index it
	b: strings.Builder
	b.length = 3 // want: Builder fields: buf: [dynamic]byte
	f := Enemy{1, {}} // want: Enemy fields: health: int
	i: os.File_Info
	i.modified = {} // want: File_Info fields: fullpath: string
	_ = e.position.length // want: use len(x)
	_ = e.position.forward // want: [3]f32 has the fields xyz, alone or together
	e.append(1) // want: Odin has no methods, so call append, one of
}
