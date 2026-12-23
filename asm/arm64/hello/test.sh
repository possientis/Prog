#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-hello.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

printf '64 bits system call with AArch64 syntax:  '
as -o "$BUILD/hello_syscall.o" hello_syscall.s
ld -o "$BUILD/hello_syscall" "$BUILD/hello_syscall.o"
"$BUILD/hello_syscall" > "$BUILD/actual"
printf 'Hello World!\n' > "$BUILD/expected"
cmp "$BUILD/expected" "$BUILD/actual"
cat "$BUILD/actual"
