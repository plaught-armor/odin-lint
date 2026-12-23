#!/usr/bin/env bash
# rules.sh [RULE...]: runs each rule on tests/rules/RULE.odin. The lines it reports must be exactly the lines
# marked `// want`. Needs build/odin-lint, see build.sh.
set -u
cd "$(dirname "$(realpath "$0")")/.."
[ $# -gt 0 ] || set -- $(basename -s .odin tests/rules/*.odin)
bad=0
for rule in "$@"; do
	case_file="tests/rules/$rule.odin"
	got="$(LINT_ARGS="-rules:$rule" ./lint.sh "$case_file")"; rc=$?
	if [ "$rc" -gt 1 ]; then echo "FAIL $rule: could not run"; bad=1; continue; fi
	want="$(grep -nE '// want( |$)' "$case_file" | cut -d: -f1)"
	lines="$(sed -E 's/^[^:]*:([0-9]+):.*/\1/' <<<"$got" | sort -nu)"
	if [ "$want" = "$lines" ]; then
		echo "ok   $rule: $(wc -l <<<"$want") bugs found, nothing else reported"
	else
		bad=1; echo "FAIL $rule (< missed, > not a bug):"; diff <(echo "$want") <(echo "$lines") | grep '^[<>]'; echo "$got"
	fi
done
exit $bad
