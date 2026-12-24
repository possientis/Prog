#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

printf '\nARM64 coverage: hello-world, extern quad/dword/word/byte (C/C++), and multiplication (unsigned 8/16/32/64-bit; signed 8/16/32-bit); remaining examples not yet ported.\n'
./hello/test.sh
./extern/test.sh
./mul/test.sh

printf '\nARM64 tests completed successfully\n\n'
