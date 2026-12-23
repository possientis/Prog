#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

printf '\nARM64 coverage: syscall hello-world only; remaining examples not yet ported.\n'
./hello/test.sh

printf '\nARM64 tests completed successfully\n\n'
