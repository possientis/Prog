#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

printf '\nARM64 coverage: hello-world, extern, multiplication, and 8-bit carry/borrow; register and ISA examples not yet ported.\n'
./hello/test.sh
./extern/test.sh
./mul/test.sh
./carry/test.sh

printf '\nARM64 tests completed successfully\n\n'
