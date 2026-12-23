package members

Enemy :: struct {
	health:  int,
	severed: bool,
}

sever :: proc(e: ^Enemy) {
	e.severed = true
}

Player :: struct {
	using body: Enemy,
	name:       string,
}

// Too long to show whole.
Wide :: struct {
	first_long_name:   map[string][dynamic]Enemy,
	second_long_name:  map[string][dynamic]Enemy,
	third_long_name:   map[string][dynamic]Enemy,
	fourth_long_name:  map[string][dynamic]Enemy,
	fifth_long_name:   map[string][dynamic]Enemy,
	sixth_long_name:   map[string][dynamic]Enemy,
	seventh_long_name: map[string][dynamic]Enemy,
	eighth_long_name:  map[string][dynamic]Enemy,
	ninth_long_name:   map[string][dynamic]Enemy,
	thing_colour:      [4]f32,
}

main :: proc() {
	m: [dynamic]int
	m.append(1) // want: Odin has no methods, so call append, one of
	m.push(1) // want: append(&x, item)
	e: Enemy
	e.sever = true // want: unless the field severed: bool is meant
	p: Player
	p.armour = 1 // want: and through using, Enemy fields: health: int
	w: Wide
	w.colour_of_thing = m // want: thing_colour: [4]f32, out of first_long_name, second_long_name
}
