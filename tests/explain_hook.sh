#!/usr/bin/env bash
# Tests integrations/claude-code/odin-explain.sh. Needs build/odin-lint, see build.sh.
set -u
here="$(dirname "$(realpath "$0")")"
hook="$here/../integrations/claude-code/odin-explain.sh"
errors="$(odin check "$here/explain/types" 2>&1)"
failed=0

# expect NAME EVENT TEXT INPUT: the added context must be for EVENT and hold TEXT; an empty TEXT wants no output.
expect() {
	local out got
	out="$(bash "$hook" <<<"$4")"
	got="$(jq -r --arg e "$2" '.hookSpecificOutput | select(.hookEventName == $e) | .additionalContext' <<<"$out" 2>/dev/null)"
	if { [ -z "$3" ] && [ -z "$out" ]; } || { [ -n "$3" ] && [[ "$got" == *"$3"* ]]; }; then
		echo "ok    $1"
	else
		echo "FAIL  $1: wanted '$3', got: $out"
		failed=1
	fi
}

# call EVENT COMMAND TEXT makes what the hook is given.
call() {
	jq -n --arg e "$1" --arg c "$2" --arg t "$3" --arg d "$here" '{hook_event_name: $e, cwd: $d, tool_name: "Bash", tool_input: {command: $c}}
		+ if $e == "PostToolUse" then {tool_response: {stdout: "", stderr: $t}} else {error: ("Exit code 1\n" + $t)} end'
}

want="Enemy fields: health: int"
expect "failed command" PostToolUseFailure "$want" "$(call PostToolUseFailure 'odin check x' "$errors")"
expect "command that hid the failure" PostToolUse "$want" "$(call PostToolUse 'odin check x | tail' "$errors")"
expect "no Odin error" PostToolUse "" "$(call PostToolUse 'ls' 'a.odin b.odin')"
expect "help already there" PostToolUse "" "$(call PostToolUse 'odin check x' "$errors"$'\nhelp: types.odin:1: x')"
expect "other failure" PostToolUseFailure "" "$(call PostToolUseFailure 'false' 'boom')"
expect "not JSON" PostToolUse "" 'x.odin(1:1) Error: nonsense'
ODIN_LINT=/nowhere expect "checker not built" PostToolUse "" "$(call PostToolUse 'odin check x' "$errors")"
exit "$failed"
