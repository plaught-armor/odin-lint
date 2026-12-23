#!/usr/bin/env bash
# Checks that `odin-lint -explain` adds what each line marked `// want: TEXT` in tests/explain/ asks for, and says
# nothing about the other lines.
set -u
here="$(dirname "$(realpath "$0")")"
failures=0
for dir in "$here"/explain/*/; do
	name="$(basename "$dir")"
	help="$(odin check "$dir" 2>&1 | "$here/../build/odin-lint" -explain)"
	from_json="$(odin check "$dir" -json-errors 2>&1 | "$here/../build/odin-lint" -explain)"
	[ "$help" = "$from_json" ] || { echo "FAIL $name: other help for the same errors as JSON"; diff <(echo "$help") <(echo "$from_json") | head -8; failures=1; }
	wanted=0 failed=0
	for file in "$dir"*.odin; do
		base="$(basename "$file")"
		declare -A marked=()
		while IFS=: read -r line text; do
			want="${text#*// want: }"
			marked[$line]=1
			wanted=$((wanted + 1))
			# The help for a line runs until the next one starts.
			got="$(awk -v f="$base" -v l="$line" '
				/^help: / { on = 0; split($2, at, ":"); n = split(at[2], ls, ","); if (at[1] == f) for (i = 1; i <= n; i++) if (ls[i] == l) on = 1 }
				on' <<<"$help")"
			if ! grep -qF -- "$want" <<<"$got"; then
				echo "FAIL $name/$base:$line: want '$want', got: ${got:-nothing}"
				failed=1
			fi
		done < <(grep -n '// want: ' "$file")
		for line in $(grep "^help: $base:" <<<"$help" | cut -d: -f3 | tr ',' ' '); do
			[ -n "${marked[$line]:-}" ] || { echo "FAIL $name/$base:$line: help that no mark asks for"; failed=1; }
		done
		unset marked
	done
	if [ "$failed" = 0 ]; then echo "ok   $name: $wanted lines explained, nothing else"; else failures=1; fi
done
exit $failures
