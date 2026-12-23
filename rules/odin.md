---
paths:
  - "**/*.odin"
---

# Odin Rules

The edit gate already reports what the compiler can prove: stack pointers that
escape, reads before a store, pointers that are always nil, unused and shadowed
names, plain reads of atomics, missing switch cases. odin-lint adds the plain forms
of use after free, double free, stale pointers, leaks, data races, dropped
errors and pointers followed without a nil check.
This file covers what both can miss. Each rule names its case in odin-lint's `tests/bugs/`.

## Look it up

Odin changes monthly. Before calling a `core:` or `vendor:` procedure you have not
used in this session, grep its signature under `$(odin root)`. Do not write it from
memory.

`core:os` changed most. What `core:os/os2` had is now `core:os`; the old names are gone:

- Whole file: `data, err := os.read_entire_file(path, context.allocator)`. For standard
  input pass `os.stdin` as the path. `err` is an `os.Error`: test `err != nil`, not `!ok`.
  `os.write_entire_file` returns an `os.Error` too.
- `os.Handle` is `^os.File`, `os.Errno` is `os.Error`, `os.stream_from_handle` is
  `os.to_stream`.
- `os.get_env`, `os.read_dir`, `os.get_working_directory` and `filepath.join` take an
  allocator or return an error as well.

A constant string or array takes no variable index: copy it to a variable first. A
`[dynamic]` or `map` literal needs `#+feature dynamic-literals` at the top of the file.

## Memory

- Whoever calls `new`, `make` or a `clone` frees it. Put the `defer free` or
  `defer delete` on the next line, or return it and say in the doc comment that the
  caller owns it. (`leak`)
- After `free` or `delete`, set the variable to `nil` if it stays in scope. One
  owner frees; copies of the pointer never do. (`use_after_free`, `double_free`)
- Do not hold a pointer or slice into a `[dynamic]` array or a `map` across an
  `append`, an insert or a delete. Hold the index or the key.
  (`append_moves_array`, `insert_moves_map`)
- Nothing from `context.temp_allocator`, `fmt.tprintf` included, outlives the next
  `free_all`. To keep it, clone it with a named allocator.
  (`temp_string_after_free_all`)

## Results

- Mark every procedure that returns an error or `ok` with `@(require_results)`. The
  compiler accepts a dropped error without it. (`ignored_error`)
- Handle an error with `or_return`, or with a branch that does something. `_ =` needs
  a comment saying why the error does not matter.
- A procedure that may return a nil pointer returns `(^T, bool)`, marked
  `#optional_ok` only if callers may skip it. (`nil_sometimes`)
- Read a union with a `switch` or `v, ok := u.(T)`, not a bare `u.(T)`.
  (`wrong_union_variant`)

## Numbers

- Integer overflow wraps in silence. Where a value comes from input or grows, check
  the range before the arithmetic. (`integer_overflow`)
- Where wrapping is meant, say so with `// wraps: reason` on the line or above the
  procedure. `checked.sh` in odin-lint panics on the rest.
- A cast to a smaller integer drops bits in silence. Assert the range first.
  To take the low bits, mask first: `u8(n & 0xFF)`. (`narrowing_cast`)

## Contracts

- Assert what a procedure needs at its top, and what it promises before it returns.
- odin-lint can prove a procedure for every input: write `// requires: lo <= hi` and
  `// ensures: lo <= result` above it, `// invariant: ...` above a loop or a struct.
  Worth it for index arithmetic, packing and containers. If it reports an input that
  breaks a promise, fix the code or state the missing condition; never drop the
  contract to silence it. (`prove`)
- Give ids and units their own `distinct` type, so two of them cannot be swapped.
- Switch over every enum value. `#partial` needs a comment saying why.
- `#no_bounds_check` only on a measured hot loop, with an assert before the loop that
  covers every index in it.

## Threads

- Data shared between threads is atomic or behind a mutex, on every access.
  (`data_race`)

## Before calling it done

Run the project's tests with `-define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true`. Without it
a leaking test still passes. For code that frees memory or shares it between threads,
also run them with `-sanitize:address`, then `-sanitize:thread`. For code that does
integer arithmetic on sizes, ids or input, also run odin-lint's `checked.sh test DIR`.
