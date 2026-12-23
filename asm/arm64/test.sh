#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

printf '\nARM64 coverage: hello-world and extern quad/dword/word/byte (C/C++); remaining examples not yet ported.\n'
./hello/test.sh
./extern/test.sh

printf '\nARM64 tests completed successfully\n\n'
