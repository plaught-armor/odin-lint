# odin-lint

Makes Odin safer to write with an AI: the model writes, the compiler rejects, the
model fixes. The aim is to catch what Rust catches, and then to check contracts the
way [Rattle](https://github.com/anthropics/rattle) does. Odin cannot prove a program
correct, so the score below shows how far this gets and what is still missed.

## What is here

| Path | What it does |
|---|---|
| `integrations/claude-code/odin-check.sh` | Claude Code hook. Checks the package after every `.odin` edit and hands failures back to the model. |
| `integrations/claude-code/odin-check-shell.sh` | Claude Code hook. The same check for `.odin` files that a shell command wrote. |
| `integrations/claude-code/odin-explain.sh` | Claude Code hook. Adds help to Odin errors in the output of a shell command. |
| `check/` | The checker itself, `odin-lint`: bugs the compiler accepts. Built by `build.sh`, run on a package by `lint.sh PATH`. |
| `checked.sh` | Builds, runs or tests a package with arithmetic that panics when the result does not fit. |
| `rules/odin.md` | Rules for what the compiler cannot see. Loads when an `.odin` file is read. |
| `tests/rules/` | Per checker rule, code it must report (marked `// want`) and code it must not. `tests/rules.sh` runs them. |
| `tests/strict/` | Cases for strict mode: bugs, clean code, and right code it refuses all the same. `tests/strict.sh` runs them. |
| `tests/bugs/` | One small program per kind of bug, each marked with the tool that catches it. |
| `tests/bugs.sh` | Runs them all and fails if any mark is wrong. `--check-only` builds nothing. |
| `tests/checked.sh` | Tests `checked.sh` on the package in `tests/checked/`. |
| `tests/explain/` | Broken code and the help each line must get. `tests/explain.sh` runs it. |
| `tests/hook.sh`, `tests/explain_hook.sh` | Test the hooks. |

## Score

The first tool that notices each of the 20 bugs in `tests/bugs/`:

| Tool | When | Bugs |
|---|---|---|
| `check` | every edit | 3 |
| `vet` | every edit | 4 |
| `lint` | every edit | 9 |
| `run`: the program stops by itself | when a test reaches the bug | 2: `index_out_of_range`, `wrong_union_variant` |
| `checked`: `checked.sh` | when a test run through it reaches the bug | 2: `integer_overflow`, `narrowing_cast` |

So 16 of 20 are stopped at the edit, and the other 4 when a test reaches them. These are the simplest form of each bug; a harder
form can get past.

## The checker

It follows each procedure from top to bottom, through branches, loops and `defer`, with
names and types from the compiler.

- `freed`: memory used, freed again or returned after `free` or `delete`.
- `stale`: a pointer or slice used after an `append`, an insert or a delete may have moved
  what it points to, or temporary memory used after `free_all`.
- `shared`: data that a thread and other code both touch without a lock, an atomic or a join
  between them.
- `leak`: memory from the default allocator that some way out of the procedure neither frees nor
  hands on.
- `ignored`: an error or ok flag that a statement drops, or an error dropped with `_` and no
  comment saying why.
- `nil`: a pointer followed before anything looked at it, when it came from a procedure with a
  `return nil`, or from `&m[key]` on a map that may not have the key.

`leak` stays silent where it cannot be sure: memory kept in fields or elements, a free under a
condition, procedures that may run with another `context.allocator`, and `main`. An allocator set
by another package is not seen, so code meant for an arena can be reported.
`freed` and `stale` do not look inside called procedures, so they miss a pointer that a call
made stale. Every rule sees one file at a time.
`nil` was measured on 137 real packages (2026-12-22) and reported one line, in a test, where the pointer
cannot be nil. So it is quiet, but only the planted cases show what it catches.
A rule for narrowing casts was written and left out (2026-12-22): it found its planted cases, but
289,000 lines of real code gave 150 findings, and two random samples, 25 and 12, held no bug.

To accept a line it reports, put `// lint:ignore RULE: reason` above it.

## Strict mode (pilot)

The rules above look for known bugs and are silent about what they cannot follow. Strict mode does the reverse: it
refuses every line it cannot show to be memory safe, including lines it does not understand.

```sh
LINT_ARGS=-strict ./lint.sh PATH
```

It looks for use after free, double free, freeing memory that is not owned, pointers and slices that outlive what they
point to, and pointers into a container that has since grown. What a procedure does with its arguments is worked out
from its body, so bugs split over several files are found without annotations. Three comments tell it what it cannot
see:

| Comment | Where | Meaning |
|---|---|---|
| `// static` | a struct field | it only holds literals |
| `// trusted: reason` | an import | its procedures only borrow what they are given |
| `// unsafe: reason` | a line, or the one above | the programmer vouches for it |

Results so far. Refused counts the lines of the package itself, not of packages it imports:

| Package | Lines without tests | Refused | Marks needed |
|---|---|---|---|
| `ballistics-odin`: `ballistics`, `hit` | 1,162 | 0 | 0 |
| `wire/interest` | 757 | 4 | 5, one of them on an import |
| `wire/transport` | 1,630 | 169 | not tried |
| `wire/codec` | 7,639 | 625 | not tried |
| `gore-odin`: `gib`, `gore`, `pool`, `viscera` | 2,880 | 0 | 0 |
| `motion-odin`: `juice` | 182 | 0 | 0 |
| `check/`, this checker | 9,643 | 1,895 | not tried |

It suits code that computes on its own data. Code that talks to the system, casts pointers or leans on a large
library gets too many refusals to be worth it yet.

Limits:

- It is tested, not proven. A bug it accepts is a bug in strict mode: add it to `tests/strict/bugs/`.
- It does not cover leaks, races, overflow (see below), nil, a bad index, or freeing with another allocator than the
  one that allocated. Nil and a bad index stop the program.
- `_test.odin` files are not checked.
- Packages imported by a relative path are checked along with the one named, and what is refused in them is reported
  too. A `// trusted` mark on the import leaves a package out. A short list of core packages (`TRUSTED_CORE` in
  `check/strict.odin`) can be used for the calls it knows to be harmless; any other import, such as one from a
  collection, needs the mark.
- Types are told apart by name only. Two packages that use the same names in a circle are refused.
- A slice stored in a struct counts as handed over for good. `interest.set_positions_2d`, which keeps the caller's
  slice, cannot be called twice with the same one from strict code.
- `tests/strict/limits/` has other right code that it refuses.

## Overflow

Odin wraps integers in silence and has no flag to stop it. `checked.sh` runs `odin` on a copy of the package, and of the
packages it imports from outside the compiler, in which `+`, `-`, `*` and casts to integers panic when the result does not
fit:

```sh
./checked.sh test ~/game/net -collection:wire=$HOME/wire
# /home/me/game/net/ring.odin(107) Overflow: 65517 + 64 does not fit in u16
```

Rust debug builds do this for arithmetic. For casts this goes further than Rust: a cast panics when a signed integer does
not fit a smaller type, or a float does not fit at all. Casts from an unsigned integer, or to a type of the same size or
larger, are how code takes bits, and pass.

Say that wrapping is meant with `// wraps: reason`, on the line or in the comment above the procedure. Two kinds of hashing
need no mark: a factor or term that takes up more than half the bits of its unsigned type, and products joined with `~`.

Operations whose type the checker cannot tell are left alone, and the count is printed. Packages that came with the
compiler are used as they are, and so is their arithmetic.

## Help with compile errors

Odin has too little public code for a model to know its library by heart, so it guesses names from Go or Rust and
then searches for the right one. `odin-lint -explain` reads the compiler's errors and adds what they leave out:

```
$ odin check game 2>&1 | odin-lint -explain
help: game.odin:12: there is no testing.errorf; use, from "core:testing": expectf :: proc(t: ^T, ok: bool, ...
help: game.odin:20: add `import "core:slice"`
help: game.odin:31: hurt is not a field; Odin has no methods, so call enemy_hurt :: proc(e: ^Enemy, by: int)
help: game.odin:40,44: follows from another error, fix that one first
```

Everything it names is looked up in the source, so it exists in the version in use. It reads the plain output and that of
`-json-errors`, from a file or from standard input. Collections come from `ols.json`, `-collection:NAME=DIR` or the
folders above the file.

To measure it, real code was broken in five ways that AI sessions break it (a wrong field, a wrong name, an argument left
out, a missing import, a method call). Of 553 broken programs, the compiler's own message held the answer for 205, and
the message with this help for 528. The breaks were made by a script, so this shows how often the answer is there, not
how much faster a model gets to working code.

`bench/bench.py` measures that. A model without tools writes 12 small programs, each with hidden tests, and gets the
errors back until the tests pass. One run of each with Haiku 5.5, on 2026-12-22:

|                                     | right at first try | tries in all | output tokens |
| ----------------------------------- | ------------------ | ------------ | ------------- |
| Rust                                | 12 of 12           | 12           | 47,013        |
| Odin                                | 7 of 12            | 18           | 67,596        |
| Odin, with `rules/odin.md` and help | 2 of 12            | 22           | 106,128       |

A right answer counts as right whatever the exit status, as the tasks name none; that decided two of the 36 runs.

The help did not make Odin faster here. It comes after the first failure, and in both Odin rows nearly every program was
right at the second try, so there was little left to save. One run each is too few to say that the rules make a first
try worse. What did cost tries was old library names: 13 of the 16 programs that did not compile used a `core:os` from
before 2026. `rules/odin.md` and `-explain` have named the new ones since then; that is not measured yet.

## Install

Needs `odin`, `jq` and `git`. Run `./build.sh` first: without the checker, the hook does
its first two passes and then says the third did not run. claude-sync's `install.sh` does this when the two repos
sit side by side. By hand:

```sh
ln -s "$PWD/integrations/claude-code/odin-check.sh" ~/.claude/hooks/
ln -s "$PWD/rules/odin.md" ~/.claude/rules/
```

Then add this to `hooks.PostToolUse` in `~/.claude/settings.json`:

```json
{
  "matcher": "Edit|Write",
  "hooks": [
    {"type": "command", "command": "bash \"$HOME/.claude/hooks/odin-check.sh\"", "timeout": 45}
  ]
}
```

For help with errors from shell commands, link `odin-explain.sh` the same way and add this to both
`hooks.PostToolUse` and `hooks.PostToolUseFailure`, as a failed command only reaches the second:

```json
{
  "matcher": "Bash",
  "hooks": [
    {"type": "command", "command": "bash \"$HOME/.claude/hooks/odin-explain.sh\"", "timeout": 15}
  ]
}
```

`odin-check.sh` hears only of the Edit and Write tools. Models also write files with a Python script, `sed -i` or a
here-document, and in some projects that is nearly every edit. For those, link `odin-check-shell.sh` beside it and add:

```json
{
  "matcher": "Bash",
  "hooks": [
    {"type": "command", "command": "bash \"$HOME/.claude/hooks/odin-check-shell.sh\"", "timeout": 90}
  ]
}
```

It costs 15 to 45 ms on a command that wrote no Odin, and a second or two on one that did. Its header says which files
it cannot find.

Collections come from an `ols.json` above the file. One that is not listed there is looked for in the folders above:
`wire:codec` is `wire/codec`, or else `codec`, in the nearest of them that has every package the file imports from
`wire`. If there is none, the hook reports that it could not check the file.

## Tests in your project

The hooks see only Claude's own edits, and hold only changed lines to the strict flags. So
a project's test script should use the same flags, and fail on leaks:

```sh
odin test pkg -vet -vet-style -vet-semicolon -vet-tabs -vet-nil-deref \
	-vet-uninitialized -vet-atomic-access -vet-using-param -warnings-as-errors \
	-define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true
```

Run the tests through `checked.sh test` as well; it needs neither the `-vet` flags nor a change to the project.

These flags need an Odin from December 2026 or later.
