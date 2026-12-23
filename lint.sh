#!/usr/bin/env bash
# lint.sh PATH [ODIN FLAGS...]: runs odin-lint on a package folder or one .odin file.
# Flags after PATH go to `odin check`, e.g. -collection:wire=../wire.
# Exit status is odin-lint's: 0 clean, 1 findings, 2 could not run.
set -u
here="$(dirname "$(realpath "$0")")"
bin="${ODIN_LINT:-$here/build/odin-lint}"
[ $# -gt 0 ] || { sed -n 2,4p "$0"; exit 2; }
[ -x "$bin" ] || { echo "lint.sh: $bin is missing, run ./build.sh" >&2; exit 2; }
target="$1"; shift
[ -f "$target" ] && set -- -file "$@"
sem="$(mktemp --suffix=.json)"
trap 'rm -f "$sem"' EXIT
rm -f "$sem"
said="$("${ODIN:-odin}" check "$target" -no-entry-point -thread-count:4 -max-error-count:500 \
	-export-semantics:json -export-semantics-file:"$sem" "$@" 2>&1)" || { echo "$said" >&2; exit 2; }
"$bin" "$sem" ${LINT_ARGS:-}
