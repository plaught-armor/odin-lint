package imports

import "core:json" // want: there is import "core:encoding/json"
import "core:os/os2" // want: there is import "core:os"

main :: proc() {
	_, _ = json.marshal(1)
	os2.exit(0)
}
