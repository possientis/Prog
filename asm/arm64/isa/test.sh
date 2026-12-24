#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-isa.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

printf '\nTesting ARM64 MOV/load-store operand forms...\n'
as --fatal-warnings -o "$BUILD/mov.o" mov.s
ld -o "$BUILD/mov" "$BUILD/mov.o"
"$BUILD/mov" > "$BUILD/actual"
: > "$BUILD/expected"
cmp "$BUILD/expected" "$BUILD/actual"
printf 'ARM64 ISA tests completed successfully (MOV/load-store; other opcodes pending)\n\n'
