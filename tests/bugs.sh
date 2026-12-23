#!/usr/bin/env bash
# Measures which tool first catches each bug in tests/bugs, and compares it with
# the "// caught:" line at the top of the file. Any difference fails, better or
# worse, so the recorded score is always the true one. The tool's output must also
# hold the "// says:" text, so a catch for some other reason does not count.
#
#     tests/bugs.sh [--check-only] [NAME...]
#
# Tiers, earliest first:
#   check  plain `odin check`
#   vet    the hook's strict flags
#   lint   odin-lint, the hook's third pass (needs build/odin-lint)
#   run    a debug build stops by itself (bounds check, nil, bad union, abort)
#   asan   -sanitize:address, leaks included
#   tsan   -sanitize:thread
#   checked  checked.sh, where arithmetic that does not fit panics
#   none   nothing notices
#
# --check-only stops after lint and builds nothing.
set -euo pipefail

repo=$(cd "$(dirname "$0")/.." && pwd)
export ODIN="${ODIN:-odin}"
export repo
export work="$repo/build/bugs"
export check_only=0
if [ "${1:-}" = --check-only ]; then
	check_only=1
	shift
fi
eval "$(sed -n '/^STRICT=(/,/)$/p' "$repo/integrations/claude-code/odin-check.sh")"
export strict="${STRICT[*]}"
mkdir -p "$work"

# built FILE NAME FLAGS... builds and runs; true when the program failed.
built() {
	local file=$1 exe="$work/$2"
	shift 2
	if ! timeout 60 "$ODIN" build "$file" -file -debug -thread-count:2 -out:"$exe" "$@" >"$exe.log" 2>&1; then
		echo "BUILD FAILED: $exe.log" >&2
		return 1
	fi
	! timeout 20 "$exe" >>"$exe.log" 2>&1
}

# overflows FILE NAME builds and runs a copy of FILE, as a package of its own, with checked.sh.
overflows() {
	local exe="$work/$2"
	mkdir -p "$exe.d"
	cp "$1" "$exe.d/"
	if ! timeout 60 "$repo/checked.sh" build "$exe.d" -thread-count:2 -out:"$exe" >"$exe.log" 2>&1; then
		echo "BUILD FAILED: $exe.log" >&2
		return 1
	fi
	! timeout 20 "$exe" >>"$exe.log" 2>&1
}

# linted FILE LOG is true when odin-lint reports something in FILE.
linted() {
	local rc=0
	"$repo/lint.sh" "$1" >"$2" 2>&1 || rc=$?
	[ "$rc" -le 1 ] || echo "LINT FAILED: $2" >&2
	[ "$rc" -eq 1 ]
}

tier() {
	local file=$1 name
	name=$(basename "$file" .odin)
	if ! "$ODIN" check "$file" -file -thread-count:2 >"$work/$name.check.log" 2>&1; then
		echo check
	elif ! "$ODIN" check "$file" -file -thread-count:2 $strict >"$work/$name.vet.log" 2>&1; then
		echo vet
	elif linted "$file" "$work/$name.lint.log"; then
		echo lint
	elif [ "$check_only" = 1 ]; then
		echo later
	elif built "$file" "$name.run"; then
		echo run
	elif built "$file" "$name.asan" -sanitize:address; then
		echo asan
	elif built "$file" "$name.tsan" -sanitize:thread; then
		echo tsan
	elif overflows "$file" "$name.checked"; then
		echo checked
	else
		echo none
	fi
}

one() {
	local want got says name mark=ok
	name=$(basename "$1" .odin)
	want=$(sed -n '1s|^// caught: ||p' "$1")
	says=$(sed -n '2s|^// says: ||p' "$1")
	got=$(tier "$1")
	if [ "$got" = later ]; then
		case "$want" in check | vet | lint) mark=WRONG ;; esac
	elif [ "$got" != "$want" ]; then
		mark=WRONG
	elif [ -n "$says" ] && ! grep -qF -- "$says" "$work/$name.$got.log"; then
		mark=WRONG
	fi
	printf '%-7s %-7s %-5s %s\n' "$got" "$want" "$mark" "$name"
}
export -f built overflows linted tier one

printf '%-7s %-7s\n' got want
if [ $# -gt 0 ]; then
	cases=("${@/%/.odin}")
	cases=("${cases[@]/#/$repo/tests/bugs/}")
else
	cases=("$repo"/tests/bugs/*.odin)
fi
printf '%s\n' "${cases[@]}" | xargs -P 4 -I{} bash -c 'one {}' | sort | tee "$work/result"
! grep -q WRONG "$work/result"
