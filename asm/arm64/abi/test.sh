#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-abi.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

as --fatal-warnings -o "$BUILD/probe.o" check_preserved_gprs.s
set -- "$BUILD/probe.o"
for name in test_mul_8bits test_mul_16bits test_mul_32bits test_mul_64bits \
            test_imul_8bits test_imul_16bits test_imul_32bits
do
  as --fatal-warnings -o "$BUILD/$name.o" "../mul/$name.s"
  set -- "$@" "$BUILD/$name.o"
done
for name in add_carry_8bits sub_carry_8bits
do
  as --fatal-warnings -o "$BUILD/$name.o" "../carry/$name.s"
  set -- "$@" "$BUILD/$name.o"
done
gcc -O2 -Wall -Wextra -Werror ../../64bits/abi/test_preserved_gprs.c \
  "$@" -o "$BUILD/test_preserved_gprs"
"$BUILD/test_preserved_gprs"
printf '\nARM64 preserved-register tests completed successfully\n\n'
