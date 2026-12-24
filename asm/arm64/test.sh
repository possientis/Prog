#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

printf '%s\n' '' 'ARM64 coverage:' \
  '  hello-world, register views/SIMD loads, extern' \
  '  multiplication, 8-bit carry/borrow' \
  '  ABI: preserved general-purpose registers' \
  '  ISA: MOV/AND/OR/XOR/ADD/SUB/ADC/SBB/CMP' \
  '  Scope: active 64-bit families' \
  '  Legacy 32-bit/standalone coverage gaps: see AUDIT'
./hello/test.sh
./test_register.sh
./extern/test.sh
./mul/test.sh
./carry/test.sh
./abi/test.sh
./isa/test.sh

printf '\nARM64 tests completed successfully\n\n'
