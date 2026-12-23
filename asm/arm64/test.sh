#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

printf '\nARM64 coverage: syscall/libc write, printf macro, and assembly/C/C++ calling assembly; remaining examples not yet ported.\n'
./hello/test.sh

printf '\nARM64 tests completed successfully\n\n'
