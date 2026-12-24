#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-carry.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

for operation in add sub
do
  name=${operation}_carry_8bits
  printf '\nTesting ARM64 8-bit %s carry/borrow...\n' "$operation"
  as -o "$BUILD/$name.o" "$name.s"
  gcc -Wall -Wextra -Werror "../../64bits/carry/test_$name.c" \
    "$BUILD/$name.o" -o "$BUILD/test_$name"
  "$BUILD/test_$name"
  printf 'All byte operand pairs passed.\n'
done

printf '\nARM64 carry/borrow tests completed successfully\n\n'
