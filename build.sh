#!/usr/bin/env bash
# Builds build/odin-lint.
set -eu
cd "$(dirname "$(realpath "$0")")"
mkdir -p build
odin build check -out:build/odin-lint -o:speed -vet -vet-style -vet-semicolon -vet-tabs -vet-nil-deref \
	-vet-uninitialized -vet-atomic-access -vet-using-param -warnings-as-errors -thread-count:4
