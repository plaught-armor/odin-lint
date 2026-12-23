#!/usr/bin/env bash
# checked.sh build|run|test|check DIR [ODIN FLAGS...] [-- PROGRAM ARGS...]
# Runs `odin` on a copy of the package, and of every package it imports from outside the compiler, in which integer
# arithmetic and casts panic when the result does not fit. Mark intended wrapping with `// wraps: reason`. The originals
# are not touched; the copy goes to $CHECKED_OUT, or a folder in ~/.cache/odin-lint that the next run writes over.
set -u
here="$(dirname "$(realpath "$0")")"
bin="${ODIN_LINT:-$here/build/odin-lint}"
odin="${ODIN:-odin}"
[ $# -gt 1 ] || { sed -n 2,5p "$0"; exit 2; }
[ -x "$bin" ] || { echo "checked.sh: $bin is missing, run ./build.sh" >&2; exit 2; }
command="$1"; main="$(realpath "$2")"; shift 2
[ -d "$main" ] || { echo "checked.sh: $main is not a folder" >&2; exit 2; }
flags=(); collections=(); args=(); has_out=0
while [ $# -gt 0 ]; do
	case "$1" in
	--) args=("$@"); break;;
	-collection:*) value="${1#-collection:}"; collections+=("-collection:${value%%=*}=$(realpath "${value#*=}")");;
	-vet*|-warnings-as-errors|-strict-style) ;; # for the original, not for the copy
	-out:*) has_out=1; flags+=("$1");;
	*) flags+=("$1");;
	esac
	shift
done
cache="${XDG_CACHE_HOME:-$HOME/.cache}/odin-lint"
out="${CHECKED_OUT:-$cache/checked-$(basename "$main")-$(cksum <<<"$main" | cut -d' ' -f1)}"
mkdir -p "$out/odin_lint_checked" || exit 2
out="$(realpath "$out")"
if command -v flock >/dev/null; then exec 9>"$out/lock"; flock 9; fi
# Files left by an earlier run may be copies of files that are gone, so switch all of them off first.
find "$out" -name '*.odin' -print0 | while IFS= read -r -d '' old; do
	printf '#+build ignore\npackage ignored\n' >"$old"
done
cp "$here/checked/arith.odin" "$out/odin_lint_checked/"

# Each package once, starting from the main one and following imports.
declare -A seen=()
queue=("$main")
for ((i = 0; i < ${#queue[@]}; i++)); do
	dir="$(realpath "${queue[i]}")"
	[ -z "${seen[$dir]:-}" ] || continue
	seen[$dir]=1
	sem="$out/semantics.json"; : >"$sem"
	said="$("$odin" check "$dir" -no-entry-point -max-error-count:500 -export-semantics:json \
		-export-semantics-file:"$sem" "${collections[@]}" $(printf '%s\n' "${flags[@]}" | grep '^-define:') 2>&1)" ||
		{ echo "$said" >&2; exit 2; }
	more="$("$bin" "$sem" -checked:"$out" "${collections[@]}")" || exit 2
	while IFS= read -r found; do [ -z "$found" ] || queue+=("$found"); done <<<"$more"
done

[ $has_out = 1 ] || [ "$command" = check ] || flags+=("-out:$out/program")
"$odin" "$command" "$out$main" -collection:checked="$out" -collection:originals=/ "${flags[@]}" "${args[@]}"
