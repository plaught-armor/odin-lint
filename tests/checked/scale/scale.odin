package scale

twice :: proc(v: u8) -> u8 {
	return v * 2 // says: 255 * 2 does not fit in u8
}
