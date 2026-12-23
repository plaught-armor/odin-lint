#!/usr/bin/env bash
# Builds tests/checked with checked.sh and runs each case in it: "fits" must finish, and every other must stop at the
# line with its `// says:` text, with that text.
set -u
repo=$(cd "$(dirname "$0")/.." && pwd)
exe="$repo/build/checked_cases"
main="$repo/tests/checked/main.odin"
"$repo/checked.sh" build "$repo/tests/checked" -out:"$exe" -thread-count:4 || exit 2

bad=0
result() {
	if [ "$2" = "$3" ]; then echo "ok   $1"; else echo "BAD  $1"; echo "     want $2"; echo "     got  $3"; bad=1; fi
}
said=$("$exe" fits 2>&1); result fits "0 " "$? $said"
for name in $(sed -n 's/^\tcase "\(.*\)":$/\1/p' "$main" | grep -vx fits); do
	file=$main
	[ "$name" != import ] || file="$repo/tests/checked/scale/scale.odin"
	want=$(grep -n '// says: ' "$file" | if [ "$name" = import ]; then cat; else
		grep "^$(($(grep -n "case \"$name\":" "$main" | cut -d: -f1) + 1)):"; fi)
	said=$( { "$exe" "$name" 2>&1; } 2>/dev/null )
	result "$name" "$file(${want%%:*}) Overflow: ${want##*says: }" "$said"
done
exit $bad
