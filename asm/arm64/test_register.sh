#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-register.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

printf 'Testing ARM64 register views and SIMD loads...\n'
as -o "$BUILD/register.o" register.s
ld -o "$BUILD/register" "$BUILD/register.o"
"$BUILD/register" > "$BUILD/actual"
printf 'register.s is running ...\n' > "$BUILD/expected"
cmp "$BUILD/expected" "$BUILD/actual"
cat "$BUILD/actual"
printf 'ARM64 register tests completed successfully\n'
