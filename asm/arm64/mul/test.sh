#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-mul.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

for bits in 8 16 32 64
do
  name=test_mul_${bits}bits
  printf '\nTesting ARM64 unsigned %s-bit multiplication...\n' "$bits"
  as -o "$BUILD/$name.o" "$name.s"
  gcc -Wall -Wextra -Werror "../../64bits/mul/$name.c" \
    "$BUILD/$name.o" -o "$BUILD/$name"
  "$BUILD/$name"
done

for bits in 8 16 32
do
  name=test_imul_${bits}bits
  printf '\nTesting ARM64 signed %s-bit multiplication...\n' "$bits"
  as -o "$BUILD/$name.o" "$name.s"
  gcc -Wall -Wextra -Werror "../../64bits/mul/$name.c" \
    "$BUILD/$name.o" -o "$BUILD/$name"
  "$BUILD/$name"
done

printf '%s\n' '' 'ARM64 multiplication tests completed successfully' \
  '  Unsigned: 8/16/32/64-bit' \
  '  Signed: 8/16/32-bit' ''
