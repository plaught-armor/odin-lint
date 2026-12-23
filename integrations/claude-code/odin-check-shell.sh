#!/usr/bin/env bash
# PostToolUse hook (matcher: Bash). Models often write files from the shell, with a Python script, `sed -i` or a
# here-document, and odin-check.sh never hears of it. This finds the .odin files that the command wrote and hands
# each to odin-check.sh, so a broken edit shows at once and not at the next build.
#
# A file counts when it is in a git repository that the command names or ran in, differs from HEAD or is untracked,
# and was written while the command ran. Not found: files in no repository, those committed by the same command, and
# those of a repository named only inside a script. Another program that writes in the same moment is mixed in.
#
# Silent when the command's own output already holds compiler errors: odin-explain.sh deals with those.
#
# Env: ODIN_CHECK_MAX is how many files one command gets checked (8). See odin-check.sh for the others.

set -u

now="$EPOCHREALTIME"
input="$(cat)"
case "$input" in
*".odin("*" Error: "*) exit 0 ;;
esac
{ IFS= read -r cwd; IFS= read -r ms; IFS= read -r -d '' command; } < <(
	jq -r '(.cwd // ""), (.duration_ms // "" | tostring), (.tool_input.command // "")' <<<"$input" 2>/dev/null
)
case "$ms" in
"" | *[!0-9]*) exit 0 ;; # no way to tell what the command wrote
esac
since="$(awk -v n="$now" -v ms="$ms" 'BEGIN { printf "%.3f", n - ms / 1000 - 0.5 }')"

# Repositories: of the folder it ran in, and of each path in the command, relative ones from every folder so far.
bases=()
declare -A roots=() seen=()
visit() {
	local dir="$1" root
	while [ ! -d "$dir" ]; do
		case "$dir" in
		*/?*) dir="${dir%/*}" ;;
		*) return ;;
		esac
	done
	[ -n "${seen[$dir]:-}" ] || [ "${#seen[@]}" -ge 40 ] && return
	seen[$dir]=1
	bases+=("$dir")
	root="$(git -C "$dir" rev-parse --show-toplevel 2>/dev/null)" && roots[$root]=1
}
[ -d "$cwd" ] && visit "$cwd"
while IFS= read -r path; do
	path="${path//[\"\']/}"
	path="${path/#\~/$HOME}"
	path="${path/#\$HOME/$HOME}"
	case "$path" in
	/?*) visit "$path" ;;
	*) for base in ${bases[@]+"${bases[@]}"}; do [ -e "$base/$path" ] && visit "$base/$path"; done ;;
	esac
done < <(grep -oE "\"[^\"]*/[^\"]*\"|'[^']*/[^']*'|[^][:space:]\"'=;:,()]+/[^][:space:]\"';,()]*" <<<"$command" | awk '!had[$0]++' | head -60)

files=()
for root in "${!roots[@]}"; do
	while IFS= read -r -d '' file; do
		[ -f "$root/$file" ] && files+=("$root/$file")
	done < <(
		git -C "$root" diff --name-only -z HEAD -- '*.odin' 2>/dev/null
		git -C "$root" ls-files -z -o --exclude-standard -- '*.odin' 2>/dev/null
	)
done
[ "${#files[@]}" -gt 0 ] || exit 0
mapfile -t files < <(find "${files[@]}" -maxdepth 0 -newermt "@$since" | sort -u)
total="${#files[@]}"
[ "$total" -gt 0 ] || exit 0
files=("${files[@]:0:${ODIN_CHECK_MAX:-8}}")

gate="$(dirname "$(realpath "$0")")/odin-check.sh"
reports="$(printf '%s\0' "${files[@]}" | xargs -0 -P 4 -I{} bash -c \
	'jq -n --arg f "$2" "{tool_input: {file_path: \$f}}" | bash "$1"' _ "$gate" {})"
[ -n "$reports" ] || exit 0

# Two files of one package report the same compile errors: once is enough.
jq -s --argjson left "$((total - ${#files[@]}))" '
	([.[].reason // empty | split("\n")] | map({head: .[0], body: (.[1:] | join("\n"))}) | group_by(.body)
		| map(([.[].head] | unique | join("\n")) + "\n" + .[0].body)) as $blocks
	| ([.[].systemMessage // empty] | unique) as $notes
	| (if ($blocks | length) > 0 then {decision: "block", reason: (($blocks | join("\n\n"))
		+ if $left > 0 then "\n\n\($left) more changed files were not checked." else "" end)} else {} end)
	+ (if ($notes | length) > 0 then {systemMessage: ($notes | join("\n"))} else {} end)' <<<"$reports"
exit 0
