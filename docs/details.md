# Details

How each part works, what it was measured on and what it misses. Start with the [README](../README.md).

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
| Ballistics library | 1,162 | 0 | 0 |
| Network code: who sees what | 757 | 4 | 5, one of them on an import |
| Network code: sockets | 1,630 | 169 | not tried |
| Network code: encoding | 7,639 | 625 | not tried |
| Game effects library | 2,880 | 0 | 0 |
| Animation helper | 182 | 0 | 0 |
| `check/`, this checker | 9,643 | 1,895 | not tried |

It suits code that computes on its own data. Code that talks to the system, casts pointers or leans on a large
library gets too many refusals to be worth it yet.

Limits:

- It is tested, not proven. A bug it accepts is a bug in strict mode: add it to `tests/strict/bugs/`.
- It does not cover leaks, races, overflow (see below), nil, a bad index, or freeing with another allocator than the
  one that allocated. Nil and a bad index stop the program.
- `_test.odin` files are not checked.
- It is known to crash on one large package. The other parts are not affected.
- Packages imported by a relative path are checked along with the one named, and what is refused in them is reported
  too. A `// trusted` mark on the import leaves a package out. A short list of core packages (`TRUSTED_CORE` in
  `check/strict.odin`) can be used for the calls it knows to be harmless; any other import, such as one from a
  collection, needs the mark.
- Types are told apart by name only. Two packages that use the same names in a circle are refused.
- A slice stored in a struct counts as handed over for good. A procedure that keeps the caller's slice cannot be
  called twice with the same one from strict code.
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

## Proofs

The prover turns a procedure into questions for the solver [z3](https://github.com/Z3Prover/z3): can this index be out of
range, can this sum overflow, can the promise be broken? If z3 shows that the answer is no for every input, the procedure
is proved. Otherwise the report gives an input that breaks it, or says that the solver could not decide.

```sh
LINT_ARGS=-prove ./lint.sh ~/game/net      # what has a contract
LINT_ARGS=-prove:all ./lint.sh ~/game/net  # every procedure, with one line for each
```

z3 is the one that `Z3` names, or `build/z3/bin/z3` in this repo, or the one on `PATH`. It was tested with z3
5.5.0. The older 4.16.0 works too, but leaves 1 of the 149 procedures in the tests undecided.

### What to write

| comment | where | meaning |
| --- | --- | --- |
| `// requires: lo <= hi` | above a procedure | callers must see to this |
| `// ensures: result >= lo` | above a procedure | the procedure promises this |
| `// prove` | above a procedure | nothing to promise, but prove that it cannot fail |
| `// invariant: sum >= 0` | above a loop | holds before the loop and after each turn |
| `// invariant: n <= len(items)` | above a struct, or a field of it | holds for every value of this struct |
| `// makes: q` | above a procedure | sets up `q`, whose invariant need not hold yet when it is called |
| `// wraps: reason` | above a procedure, or on the line | arithmetic is meant to wrap |

The conditions are Odin expressions, with a few additions:

- `result`, or the names of the results
- `old(x)`: what `x` was when the procedure was called
- `a ==> b`: if `a`, then `b`
- `forall i in 0..<n: items[i] >= 0`, and `exists` in the same way
- `fresh(p)`: `p` is new memory, which nothing else points to
- `index`, in the invariant of a loop: how many turns are done

```odin
// requires: len(items) > 0
// ensures: forall i in 0..<len(items): items[i] <= result
largest :: proc(items: []int) -> int {
	most := items[0]
	// invariant: forall i in 0..<index: items[i] <= most
	for item in items {
		most = max(most, item)
	}
	return most
}
```

A call of a procedure with a contract is judged by the contract alone. A call of one without is judged by its body. Asserts
at the top of a procedure count as `requires`, and also stop a caller that nobody proved, so prefer them where the condition
is plain Odin.

Many simple invariants of loops are found without your help. Write one when a report about code after or in a loop makes no
sense to you: the prover knows nothing about a loop except its invariants.

The invariant of a struct holds for every value of it that exists, unused array elements and zero values included. If the
zero value breaks it, mark the procedure that sets it up with `// makes:`.

### What a proof covers

For every input that meets the `requires`, a proved procedure

- keeps its `ensures` and the invariants,
- stays within its arrays and slices, and follows no nil pointer,
- does not overflow, divide by zero or lose bits in a cast, except where `wraps` allows it,
- fails no `assert`, and meets the `requires` of what it calls.

### What it does not cover

- That a loop ends.
- Other threads. A value read atomically can be anything, and a contract about shared memory speaks for one thread only.
- Use after free. `-strict` does that.
- Callers without a contract. They are trusted to meet the `requires` and the invariants. They must also not pass a pointer
  into something that they pass whole in the same call.
- Running out of memory, unless the code asks for the error.
- Tests: they are not read, so what they do to globals is not seen.

It takes these things as given:

- The Odin compiler and z3 are right.
- A procedure from `core:` or `base:` changes only what its arguments lead to. After a callback or a foreign procedure,
  all memory and all globals are unknown.
- Allocators and loggers do not touch the data of the program.
- Code outside the package gives and keeps no pointer into the middle of an array element.

If it meets code that it does not know, it reports `cannot prove`, with the line and the reason. The common ones are generic
procedures with constant parameters, `or_break`, `#assert` in a loop, and some addresses of parts of bigger things.

### Limits and speed

A question gets about 10 seconds of work, a procedure two minutes, and up to 8 solvers run at the same time with at most
2 GB each. What the solver said is kept in `~/.cache/odin-lint/answers`, so only procedures whose questions changed are
asked again. A ballistics package takes 5 seconds the first time and a quarter of a second after that.

### How well it works

On real packages that were written without proofs in mind, with nothing added to them:

| package | proved | not proved | not understood |
| --- | --- | --- | --- |
| age of wounds | 5 | 0 | 0 |
| splashes | 11 | 0 | 0 |
| hit zones | 15 | 3 | 1 |
| ballistics | 7 | 6 | 0 |
| motion of things | 5 | 5 | 1 |
| rope | 4 | 9 | 0 |
| flickering lights | 1 | 4 | 0 |
| pools of liquid | 9 | 13 | 0 |
| flying pieces | 2 | 7 | 1 |
| soft bodies | 7 | 20 | 4 |
| wounds | 14 | 29 | 7 |
| who gets which network update | 7 | 72 | 50 |
| network packets | 24 | 232 | 319 |

"Not proved" is mostly not a bug: a condition that the author knew is written nowhere. In copies of two of these packages it
was written down. One line, an invariant that a rope has between 2 and the most points, brought `rope` from 4 to 12 of 13.
Two invariants, four `requires` and one `ensures` brought `ballistics` from 7 to 13 of 13.

Two tests look for errors in the prover itself. `tests/prove_fuzz.py` writes random procedures, runs them, and asks for a
proof of a wrong result. `tests/prove_sums.py` tries every input of random small sums. The first has seen about 4,000
procedures. It found false proofs in loops, which are fixed; the more than 900 since then had none. That is good evidence,
not certainty.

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

## The hooks

`odin-check-shell.sh` finds the `.odin` files a shell command wrote and checks each. It costs 15 to 45 ms on
a command that wrote no Odin, and a second or two on one that did. Its header says which files it cannot find.

Collections come from an `ols.json` above the file. One that is not listed there is looked for in the folders above:
`wire:codec` is `wire/codec`, or else `codec`, in the nearest of them that has every package the file imports from
`wire`. If there is none, the hook reports that it could not check the file.

If a package has contracts, `odin-check.sh` also proves them, in at most 20 seconds (`ODIN_PROVE_TIMEOUT`). Without z3, or
when the time is up, it says so and lets the edit pass.
