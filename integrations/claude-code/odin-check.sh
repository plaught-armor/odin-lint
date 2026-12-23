#!/usr/bin/env bash
# PostToolUse hook (matcher: Edit|Write). After a .odin file is written, type
# checks its package and feeds failures back to the model as a blocking reason.
#
# Four passes:
#   1. Plain check. Every compile error in the package blocks, whichever file it
#      is in: an edit here can break a caller there.
#   2. Strict vet. Only findings on lines changed since HEAD block, so older code
#      does not. A new or untracked file is held to it in full.
#   3. odin-lint, on the same lines: what the compiler accepts but should not,
#      such as memory used after `free`.
#   4. Proof, only in a package that has contracts (`// requires:`, `// ensures:` or `// prove` above a procedure).
#      Everything that cannot be proved blocks, whichever line it is on: an edit here can break a promise there.
#
# A folder of standalone programs (more than one `main`, or mixed package names) is
# not a package. There the file is checked by itself, as `odin build -file` would.
#
# Collections come from the nearest ols.json above the file, the same file the
# language server reads: {"collections": [{"name": "wire", "path": "wire"}]}
# Any other is looked for in the folders above the file, see guess_collection in check/explain.odin.
#
# Errors inside Odin's own folders never block, as no edit here can fix them.
#
# A gate that cannot run says so in a systemMessage and lets the edit through.
# It never passes in silence.
#
# Env: ODIN picks the compiler, ODIN_LINT the checker (build/odin-lint here). ODIN_CHECK_TIMEOUT is seconds per pass (20),
# ODIN_PROVE_TIMEOUT those for the proof (20). Z3 picks the solver; without it, build/z3/bin/z3 here or the z3 on PATH.

set -u

MAX_SHOWN=20
STRICT=(-vet -vet-style -vet-semicolon -vet-tabs -vet-nil-deref -vet-uninitialized
	-vet-atomic-access -vet-using-param -warnings-as-errors)

file="$(jq -r '.tool_input.file_path // empty' 2>/dev/null)"
case "$file" in
*.odin) ;;
*) exit 0 ;;
esac
[ -f "$file" ] || exit 0

note() {
	jq -n --arg m "Odin gate did not run on $file: $1" '{systemMessage: $m}'
	exit 0
}

block() {
	jq -n --arg r "Odin gate failed on $file. Fix before continuing:"$'\n'"$1" \
		'{decision: "block", reason: $r}'
	exit 0
}

odin="${ODIN:-$(command -v odin || true)}"
[ -n "$odin" ] || note "no odin on PATH"

file="$(realpath "$file")"
pkg="$(dirname "$file")"

# Editing the toolchain itself is the one time its errors are ours.
root="$(realpath "$("$odin" root 2>/dev/null)" 2>/dev/null)"
case "$file" in
"$root"/*) root="" ;;
esac

# --- collections from the nearest ols.json ---
flags=(-no-entry-point -json-errors -thread-count:4 -max-error-count:500)
dir="$pkg"
while [ "$dir" != / ]; do
	if [ -f "$dir/ols.json" ]; then
		while IFS=$'\t' read -r name path; do
			case "$path" in
			/*) ;;
			*) path="$dir/$path" ;;
			esac
			flags+=("-collection:$name=$path")
		done < <(jq -r '.collections[]? | select(.name != "core" and .name != "vendor" and .name != "base") | [.name, .path] | @tsv' "$dir/ols.json" 2>/dev/null)
		break
	fi
	dir="$(dirname "$dir")"
done

target="$pkg"
lint="${ODIN_LINT:-$(dirname "$(realpath "$0")")/../../build/odin-lint}"

# helps prints what the compiler left out of the errors in `out`, such as the signature that a call got wrong.
# It only adds to a report, so any trouble here leaves the report as it is.
helps() {
	[ -x "$lint" ] || return 0
	local text flag collections=()
	for flag in "${flags[@]}"; do
		case "$flag" in -collection:*) collections+=("$flag") ;; esac
	done
	text="$(timeout 10 "$lint" -explain "${collections[@]}" <<<"$out" 2>/dev/null)" && [ -n "$text" ] && printf '\n%s' "$text"
	return 0
}

# check FLAGS... sets out to the compiler's JSON, or to "" when the check passed.
check() {
	local rc
	out="$(timeout "${ODIN_CHECK_TIMEOUT:-20}" "$odin" check "$target" "${flags[@]}" "$@" 2>&1 >/dev/null)"
	rc=$?
	[ "$rc" -eq 124 ] && note "check timed out"
	if [ "$rc" -eq 0 ]; then
		out=""
	elif ! jq -e '.errors | length > 0' >/dev/null 2>&1 <<<"$out"; then
		note "compiler exited $rc: ${out:0:300}"
	fi
}

# show FILTER prints matching errors as file:line:col: message, capped.
show() {
	jq -r --arg f "$file" --arg root "${root:+$root/}" --argjson lines "${changed:-null}" --argjson max "$MAX_SHOWN" "
		[.errors[] | select($1)] as \$e
		| (\$e[:\$max][] | \"\(.pos.file):\(.pos.line):\(.pos.column): \(.msgs | join(\"; \"))\"),
		  (if (\$e | length) > \$max then \"... and \((\$e | length) - \$max) more\" else empty end)
	" <<<"$out"
}

# --- pass 1: compile errors, whole package ---
check
# A package can need a collection that only shows once another is known.
for _ in 1 2 3 4; do
	grep -q 'Unknown library collection' <<<"$out" && [ -x "$lint" ] || break
	found="$(timeout 10 "$lint" -explain <<<"$out" 2>/dev/null | sed -n 's/^help: .*pass \(-collection:[A-Za-z_0-9]*=.*\)$/\1/p' | sort -u)"
	[ -n "$found" ] || break
	while IFS= read -r flag; do
		case " ${flags[*]} " in *" ${flag%%=*}="*) break 2 ;; esac # already passed, and it did not help
		flags+=("$flag")
	done <<<"$found"
	check
done
if grep -qE "Redeclaration of 'main'|Different package name" <<<"$out"; then
	target="$file"
	flags+=(-file)
	check
fi
if [ -n "$out" ]; then
	grep -q 'Unknown library collection' <<<"$out" &&
		note "a collection is missing from ols.json: $(show '.msgs | join(" ") | contains("Unknown library collection")' | head -1)"
	found="$(show '$root == "" or (.pos.file | startswith($root) | not)')"
	[ -n "$found" ] && block "$found$(helps)"
	note "Odin's own packages do not compile: $(show true | head -1)"
fi

# --- pass 2: strict vet, changed lines only ---
# One of 16 files that are reused, so nothing has to be deleted. The lock keeps two runs from sharing one.
slot="${XDG_CACHE_HOME:-$HOME/.cache}/odin-lint/semantics-$(($(cksum <<<"$file" | cut -d' ' -f1) % 16))"
mkdir -p "$(dirname "$slot")"
if command -v flock >/dev/null; then exec 9>"$slot.lock"; flock 9; fi
semantics="$slot.json"
: >"$semantics" # odin leaves an old file in place when it cannot write a new one
check "${STRICT[@]}" -export-semantics:json -export-semantics-file:"$semantics" -export-semantics-for:"$file"

changed=null
if git -C "$pkg" ls-files --error-unmatch -- "$file" >/dev/null 2>&1 &&
	git -C "$pkg" rev-parse --verify -q HEAD >/dev/null 2>&1; then
	changed="$(git -C "$pkg" diff -U0 --no-color --no-ext-diff HEAD -- "$file" | awk '
		/^@@/ {
			sub(/^\+/, "", $3)
			n = split($3, a, ",")
			count = (n > 1 ? a[2] : 1)
			for (i = 0; i < count; i++) print a[1] + i
		}' | jq -sc .)"
fi

on_changed_lines='.pos.file == $f and ($lines == null or (.pos.line as $l | $lines | index($l) != null))'

if [ -n "$out" ]; then
	found="$(show "$on_changed_lines")"
	[ -n "$found" ] && block "$found"
fi

# --- pass 3: odin-lint, changed lines only ---
[ -x "$lint" ] || note "odin-lint is not built, run its build.sh"
out="$(timeout "${ODIN_CHECK_TIMEOUT:-20}" "$lint" "$semantics" -json 2>&1)"
rc=$?
case "$rc" in
0 | 1) ;;
*) note "odin-lint exited $rc: ${out:0:300}" ;;
esac
if [ "$rc" -eq 1 ]; then
	found="$(show "$on_changed_lines")"
	[ -n "$found" ] && block "$found"
fi

# --- pass 4: proof ---
case "$file" in *_test.odin) exit 0 ;; esac
sources=("$file")
[ "$target" = "$pkg" ] && mapfile -t sources < <(find "$pkg" -maxdepth 1 -name '*.odin' ! -name '*_test.odin')
grep -qE '^[[:space:]]*// (requires:|ensures:|prove[[:space:]]*$)' "${sources[@]}" || exit 0
exec 9>&- # a proof can take long, and other files need not wait for it
home="$(dirname "$(realpath "$0")")/../.."
solver="${Z3:-}"
[ -z "$solver" ] && [ -x "$home/build/z3/bin/z3" ] && solver="$home/build/z3/bin/z3"
solver="$(command -v "${solver:-z3}")" || note "it compiles, but its contracts were not proved: there is no z3, see README.md"
collections=()
for flag in "${flags[@]}"; do
	case "$flag" in -collection:*) collections+=("$flag") ;; esac
done
limit="${ODIN_PROVE_TIMEOUT:-20}"
by_hand="LINT_ARGS=-prove $(realpath "$home")/lint.sh $target"
out="$(ODIN="$odin" ODIN_LINT="$lint" Z3="$solver" LINT_ARGS=-prove timeout "$limit" nice -n 10 "$home/lint.sh" "$target" "${collections[@]}" 2>&1)"
rc=$?
case "$rc" in
0) exit 0 ;;
1) ;;
124) note "it compiles, but its contracts were not proved within $limit seconds. What was proved is remembered, so the next edit gets further. Without a limit: $by_hand" ;;
*) note "it compiles, but its contracts were not proved: ${out:0:300}" ;;
esac
found="$(grep -F '[prove]' <<<"$out")"
total="$(wc -l <<<"$found")"
[ "$total" -gt "$MAX_SHOWN" ] && found="$(head -"$MAX_SHOWN" <<<"$found")"$'\n'"... and $((total - MAX_SHOWN)) more"
block "$found"$'\n'"To see it again: $by_hand"
