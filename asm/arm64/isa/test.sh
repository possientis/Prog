#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-isa.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

: > "$BUILD/expected"
for name in mov and or xor add sub adc sbb cmp
do
  printf '\nTesting ARM64 ISA %s operand forms...\n' "$name"
  as --fatal-warnings -o "$BUILD/$name.o" "$name.s"
  ld -o "$BUILD/$name" "$BUILD/$name.o"
  "$BUILD/$name" > "$BUILD/actual"
  cmp "$BUILD/expected" "$BUILD/actual"
done
printf '%s\n' '' 'ARM64 ISA tests completed successfully' \
  '  Covered: MOV/load-store, AND/OR/XOR' \
  '           ADD/SUB, ADC/SBB, CMP' \
  '  Active opcode list complete' ''
