#!/usr/bin/env bash
# lint.sh PATH [ODIN FLAGS...]: runs odin-lint on a package folder or one .odin file.
# Flags after PATH go to `odin check`, e.g. -collection:wire=../wire.
# With LINT_ARGS=-strict or -prove the packages it imports by a relative path are checked as well, except those marked `// trusted`.
# Exit status is odin-lint's: 0 clean, 1 findings, 2 could not run.
set -u
here="$(dirname "$(realpath "$0")")"
bin="${ODIN_LINT:-$here/build/odin-lint}"
[ $# -gt 0 ] || { sed -n 2,5p "$0"; exit 2; }
[ -x "$bin" ] || { echo "lint.sh: $bin is missing, run ./build.sh" >&2; exit 2; }
target="$1"; shift
[ -f "$target" ] && set -- -file "$@"
# Prints the folders that the package in folder $1 imports by a relative path without a `// trusted` mark.
imports() {
	local f
	for f in "$1"/*.odin; do
		case "$f" in *_test.odin) continue ;; esac
		[ -f "$f" ] && awk '
			/^import[ \t]/ && !/\/\/ trusted(:|$)/ && match($0, /"[^":]+"/) { print substr($0, RSTART + 1, RLENGTH - 2) }' "$f"
	done | sort -u | while read -r path; do (cd "$1/$path" 2>/dev/null && pwd -P); done
}
case " ${LINT_ARGS:-} " in *" -strict "* | *" -prove "* | *" -prove:all "*)
	if [ -d "$target" ]; then
		folders=("$(realpath "$target")")
		for ((i = 0; i < ${#folders[@]}; i++)); do
			for f in "${folders[i]}"/*.odin; do
				case "$f" in *_test.odin) ;; *) set -- "$@" "-export-semantics-for:$f" ;; esac
			done
			while read -r found; do
				case " ${folders[*]} " in *" $found "*) ;; *) folders+=("$found") ;; esac
			done < <(imports "${folders[i]}")
		done
	fi ;;
esac
[ -z "${Z3:-}" ] && [ -x "$here/build/z3/bin/z3" ] && export Z3="$here/build/z3/bin/z3"
# One of 16 files that are reused, so nothing has to be deleted. The lock keeps two runs from sharing one. Proofs take
# long, so they have files of their own: nothing else waits for them.
case " ${LINT_ARGS:-} " in *" -prove"*) kind=prove ;; *) kind=semantics ;; esac
slot="${XDG_CACHE_HOME:-$HOME/.cache}/odin-lint/$kind-$(($(cksum <<<"$target" | cut -d' ' -f1) % 16))"
mkdir -p "$(dirname "$slot")"
if command -v flock >/dev/null; then exec 9>"$slot.lock"; flock 9; fi
sem="$slot.json"
: >"$sem" # odin leaves an old file in place when it cannot write a new one
said="$("${ODIN:-odin}" check "$target" -no-entry-point -thread-count:4 -max-error-count:500 \
	-export-semantics:json -export-semantics-file:"$sem" "$@" 2>&1)" || { echo "$said" >&2; exit 2; }
"$bin" "$sem" ${LINT_ARGS:-}
