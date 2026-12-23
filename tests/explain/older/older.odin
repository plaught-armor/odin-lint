package older // names that Odin had before 2026

import "core:os"
import "core:strconv"

main :: proc() {
	h: os.Handle // want: from "core:os": File
	_ = os.read_entire_file_from_handle(os.stdin) // want: read_entire_file_from_file :: proc(f: ^File
	_ = os.stream_from_handle(os.stdin) // want: to_stream :: proc(
	buf: [32]u8
	_ = strconv.append_int(buf[:], 3, 10) // want: write_int :: proc(
}
