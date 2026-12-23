#!/usr/bin/env bash
# strict.sh: runs strict mode on tests/strict. The lines refused must be exactly those marked `// want`.
# `bugs` is one package in several files. `clean` must pass. `limits` is right code that is refused all the same.
# `packages` is run on its folder `app`, which imports the others. Needs build/odin-lint, see build.sh.
set -u
cd "$(dirname "$(realpath "$0")")/.."
bad=0
for package in bugs clean limits packages; do
	folder="$PWD/tests/strict/$package"
	start="$folder"
	[ -d "$folder/app" ] && start="$folder/app"
	got="$(LINT_ARGS=-strict ./lint.sh "$start")"; rc=$?
	if [ "$rc" -gt 1 ]; then echo "FAIL $package: could not run"; bad=1; continue; fi
	want="$(grep -rHnE --include='*.odin' '// want( |$)' "$folder" | cut -d: -f1,2 | sed 's:.*/::' | sort -t: -k1,1 -k2,2n)"
	lines="$(sed -nE 's:^([^:]*/)?([^/:]*\:[0-9]+)\:.*:\2:p' <<<"$got" | sort -t: -k1,1 -k2,2n -u)"
	if [ "$want" = "$lines" ]; then
		echo "ok   $package: $(grep -c . <<<"$want") bugs refused, nothing else"
	else
		bad=1; echo "FAIL $package (< missed, > not a bug):"; diff <(echo "$want") <(echo "$lines") | grep '^[<>]'; echo "$got"
	fi
done
exit $bad
