#!/usr/bin/env bash
# PostToolUse and PostToolUseFailure hook (matcher: Bash). When a command's output holds errors from the Odin
# compiler, adds what the compiler left out: signatures, fields, the right package, missing imports.
#
# It never blocks and says nothing when it has nothing to add. Any trouble leaves the output as it was.
#
# Env: ODIN_LINT picks the checker (build/odin-lint here).

set -u

input="$(cat)"
# Most commands have nothing to do with Odin: leave before starting another program.
case "$input" in
*".odin("*" Error: "*) ;;
*) exit 0 ;;
esac

lint="${ODIN_LINT:-$(dirname "$(realpath "$0")")/../../build/odin-lint}"
[ -x "$lint" ] || exit 0

# A failed command's output is in `error`, that of any other in `tool_response`.
text="$(jq -r '.error // ([.tool_response.stdout?, .tool_response.stderr?] | map(strings) | join("\n"))' <<<"$input" 2>/dev/null)"
case "$text" in
"" | "help: "* | *$'\nhelp: '*) exit 0 ;; # the command asked for the help itself
esac

# Collections named in the command, with paths as the command saw them.
cwd="$(jq -r '.cwd // empty' <<<"$input" 2>/dev/null)"
[ -d "$cwd" ] && cd "$cwd"
flags=()
while IFS= read -r flag; do
	path="${flag#*=}"
	[ -d "$path" ] && flags+=("${flag%%=*}=$(realpath "$path")")
done < <(jq -r '.tool_input.command // empty' <<<"$input" 2>/dev/null | grep -oE -- '-collection:[A-Za-z_0-9]+=[^ "'"'"']+')

help="$(timeout 10 "$lint" -explain ${flags[@]+"${flags[@]}"} <<<"$text" 2>/dev/null)" || exit 0
[ -n "$help" ] || exit 0
jq -n --arg h "$help" --arg e "$(jq -r '.hook_event_name // "PostToolUse"' <<<"$input")" \
	'{hookSpecificOutput: {hookEventName: $e, additionalContext: ("From odin-lint -explain, for the Odin errors above:\n" + $h)}}'
exit 0
