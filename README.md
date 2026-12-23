# odin-lint

odin-lint helps AI coding tools write correct [Odin](https://odin-lang.org).

The Odin compiler accepts some serious mistakes, such as using memory after it was freed. AI models make those
mistakes, and they also guess at library names that do not exist. odin-lint checks the code right after each edit and
tells the model what is wrong, so it can fix it straight away.

It plugs into [Claude Code](https://claude.com/claude-code). You can also run every part by hand, with no AI involved.

## An example

This compiles without a warning:

```odin
package main

main :: proc() {
	items: [dynamic]int
	defer delete(items)
	append(&items, 1)
	first := &items[0]
	for i in 0 ..< 1000 do append(&items, i)
	first^ = 2 // the array has moved, so this writes to freed memory
}
```

odin-lint says:

```
main.odin:9:2: [stale] `first` points into `items`, which `append(&items, i)` on line 8 may have changed: take it again after that line
```

## What you get

- **A check after every edit.** Runs the compiler with its strict flags, then looks for bugs the compiler lets through:
  use after free, stale pointers, leaks, ignored errors, nil pointers and data shared between threads without a lock.
- **Better compile errors.** When the model calls something that does not exist, it is told what does, looked up in your
  own copy of Odin: ``there is no testing.errorf; use, from "core:testing": expectf``.
- **Overflow checks for your tests.** Odin wraps integers in silence. `checked.sh` runs your tests so that they stop when
  a number does not fit.
- **Rules for the model.** `rules/odin.md` is a short page of advice on writing Odin, loaded when the model opens an Odin
  file.
- **Strict mode (experimental).** Refuses any line it cannot show to be memory safe.

## Install

It has only been tested on Linux. You need `git`, `jq` and Odin from December 2026 or later.

**1. Build it.** Keep the folder afterwards, as the next step links to it.

```sh
git clone git@github.com:plaught-armor/odin-lint.git
cd odin-lint
./build.sh
```

**2. Link it into Claude Code.**

```sh
mkdir -p ~/.claude/hooks ~/.claude/rules
ln -s "$PWD"/integrations/claude-code/*.sh ~/.claude/hooks/
ln -s "$PWD/rules/odin.md" ~/.claude/rules/
```

**3. Turn it on.** Add this to `~/.claude/settings.json`. If you already have a `hooks` section, merge the entries into it.

```json
{
  "hooks": {
    "PostToolUse": [
      {
        "matcher": "Edit|Write",
        "hooks": [
          {"type": "command", "command": "bash \"$HOME/.claude/hooks/odin-check.sh\"", "timeout": 45}
        ]
      },
      {
        "matcher": "Bash",
        "hooks": [
          {"type": "command", "command": "bash \"$HOME/.claude/hooks/odin-explain.sh\"", "timeout": 15},
          {"type": "command", "command": "bash \"$HOME/.claude/hooks/odin-check-shell.sh\"", "timeout": 90}
        ]
      }
    ],
    "PostToolUseFailure": [
      {
        "matcher": "Bash",
        "hooks": [
          {"type": "command", "command": "bash \"$HOME/.claude/hooks/odin-explain.sh\"", "timeout": 15}
        ]
      }
    ]
  }
}
```

The three scripts do different jobs:

| Script | Job |
|---|---|
| `odin-check.sh` | checks a file after Claude edits it |
| `odin-check-shell.sh` | the same, for files changed by a shell command |
| `odin-explain.sh` | adds help to compile errors |

## Use it by hand

```sh
./lint.sh path/to/package                      # look for bugs
./checked.sh test path/to/package              # run tests, stop on overflow
LINT_ARGS=-strict ./lint.sh path/to/package    # strict mode
odin check path/to/package 2>&1 | ./build/odin-lint -explain    # help with compile errors
```

If a report is wrong, or the code is meant that way, put a comment above the line:

```odin
// lint:ignore stale: the array was reserved up front, so it cannot move
```

In your own test script, use the same compiler flags as the hook and fail on leaks:

```sh
odin test pkg -vet -vet-style -vet-semicolon -vet-tabs -vet-nil-deref \
	-vet-uninitialized -vet-atomic-access -vet-using-param -warnings-as-errors \
	-define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true
```

## How good is it?

It helps, but it does not make Odin as safe as Rust.

**Catching bugs.** `tests/bugs/` holds 20 small programs, each with one kind of bug. 16 are caught at the edit: 7 by the
compiler with its strict flags on, 9 by odin-lint. The other 4 are caught when a test reaches them. These are simple
versions of each bug, and harder ones can get past.

**Helping a model get there faster.** Not shown yet. In a small trial, a model wrote 12 programs in each setup and got the
errors back until its tests passed. Fewer tries is better, and 12 is perfect:

| Setup | Tries |
|---|---|
| Rust | 12 |
| Odin | 18 |
| Odin with the rules and error help | 22 |

So the help did not pay off there. That is one run with one small model (Haiku 5.5), and it did not test the check after
each edit. The most common cause of failure was old library names. The rules and the error help have covered those since,
but the trial has not been repeated.

**Proof.** Languages like [Rattle](https://github.com/anthropics/rattle) can prove that code is correct. odin-lint cannot.
No report means that it found nothing, not that there is nothing to find.

## Find your way around

| Folder | Holds |
|---|---|
| `check/` | the checker, written in Odin |
| `checked/` | the overflow checks that `checked.sh` adds |
| `integrations/claude-code/` | the Claude Code scripts |
| `rules/` | advice for the model |
| `tests/` | the tests; run the scripts in it, such as `tests/bugs.sh` |
| `bench/` | the trial above |

[docs/details.md](docs/details.md) has the rest: what each rule looks for, how strict mode works, the measurements and the
known limits.

## License

MIT
