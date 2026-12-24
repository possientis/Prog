#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

printf '\nARM64 coverage: hello-world, register views/SIMD loads, extern, multiplication, 8-bit carry/borrow, and ISA MOV/AND/OR/XOR; ISA arithmetic/comparison pending.\n'
./hello/test.sh
./test_register.sh
./extern/test.sh
./mul/test.sh
./carry/test.sh
./isa/test.sh

printf '\nARM64 tests completed successfully\n\n'
