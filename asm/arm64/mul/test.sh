#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-mul.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

printf '\nTesting ARM64 unsigned 8-bit multiplication...\n'
as -o "$BUILD/test_mul_8bits.o" test_mul_8bits.s
gcc -Wall -Wextra -Werror ../../64bits/mul/test_mul_8bits.c \
  "$BUILD/test_mul_8bits.o" -o "$BUILD/test_mul_8bits"
"$BUILD/test_mul_8bits"

printf '\nARM64 multiplication tests completed successfully (unsigned 8-bit only)\n\n'
