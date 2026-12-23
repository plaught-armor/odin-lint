#!/usr/bin/env bash
# Tests integrations/claude-code/odin-check-shell.sh. Type checks only. Needs build/odin-lint, see build.sh.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
hook="$repo/integrations/claude-code/odin-check-shell.sh"
work="$repo/build/hook"
mkdir -p "$work"
work="$(mktemp -d "$work/shell.XXXXXX")" # git-ignored, and a few small files a run
failed=0

# project NAME makes a committed package that compiles, with another in sub/.
project() {
	mkdir -p "$work/$1/sub"
	printf 'package a\n\nold :: proc() -> int {\n\treturn 1\n}\n' >"$work/$1/a.odin"
	printf 'package sub\n\nX :: 1\n' >"$work/$1/sub/sub.odin"
	git -C "$work/$1" init -q
	git -C "$work/$1" add .
	git -C "$work/$1" -c user.name=t -c user.email=t@example.invalid commit -qm start
	touch -d "1 hour ago" "$work/$1/a.odin" "$work/$1/sub/sub.odin"
}

# after CWD COMMAND [MS] [OUTPUT] is the hook's answer to a command that took MS milliseconds.
after() {
	jq -n --arg d "$1" --arg c "$2" --arg ms "${3-3000}" --arg o "${4-}" '{hook_event_name: "PostToolUse", cwd: $d, tool_name: "Bash",
		tool_input: {command: $c}, tool_response: {stdout: $o, stderr: ""}} + if $ms == "" then {} else {duration_ms: ($ms | tonumber)} end' |
		bash "$hook"
}

# expect NAME WANT TEXT OUTPUT: WANT is silent, block or note.
expect() {
	local got=silent
	[ -n "$4" ] && got=$(jq -r 'if .decision == "block" then "block" elif .systemMessage then "note" else "other" end' <<<"$4")
	if [ "$got" = "$2" ] && [[ "$4" == *"$3"* ]]; then
		echo "ok    $1"
	else
		echo "FAIL  $1: wanted $2 '$3', got $got: $4"
		failed=1
	fi
}
bad='package a\n\nuse :: proc() -> int {\n\treturn old(5)\n}\n'

project one
cd "$work"
expect "nothing written" silent "" "$(after "$work/one" 'cat a.odin')"
echo "// more" >>one/a.odin
expect "an edit that compiles" silent "" "$(after "$work/one" 'echo "// more" >> a.odin')"
printf "$bad" >one/b.odin
expect "new broken file" block "b.odin:4:" "$(after "$work/one" 'python3 - <<EOF
open("b.odin", "w")
EOF')"
expect "the errors come with help" block "help: b.odin:4: old :: proc() -> int" "$(after "$work/one" 'x')"
expect "folder named by cd" block "b.odin:4:" "$(after / "cd $work/one && sed -i s/a/b/ b.odin")"
expect "folder in a variable" block "b.odin:4:" "$(after / "D=$work/one; sed -i s/a/b/ \$D/b.odin")"
expect "relative folder" block "b.odin:4:" "$(after "$work" 'sed -i s/a/b/ one/b.odin')"
expect "relative to a folder of the command" block "b.odin:4:" "$(after / "cd $work; cat > one/b.odin")"
expect "another repository only" silent "" "$(after / 'sed -i s/a/b/ b.odin')"
expect "compiler errors in the output already" silent "" "$(after "$work/one" 'odin check .' 3000 'b.odin(4:9) Error: x')"
expect "no duration" silent "" "$(after "$work/one" 'x' '')"
touch -d "1 minute ago" one/a.odin one/b.odin
expect "broken before the command" silent "" "$(after "$work/one" 'ls')"

project "two words"
printf "$bad" >"two words/b.odin"
printf "$bad" | sed 's/use/use2/' >"two words/c.odin"
printf 'package sub\n\nY: int = "no"\n' >"two words/sub/more.odin"
out="$(after / "cd \"$work/two words\" && ./edit.py")"
expect "a path with a space" block "b.odin:4:" "$out"
expect "a second package" block "more.odin:3:" "$out"
count="$(jq -r .reason <<<"$out" | grep -c '^/.*b.odin:4:' || true)"
[ "$count" = 1 ] && echo "ok    errors of one package are shown once" || { echo "FAIL  same errors $count times"; failed=1; }
expect "more files than the limit" block "2 more changed files were not checked" "$(ODIN_CHECK_MAX=1 after "$work/two words" x)"
exit "$failed"
