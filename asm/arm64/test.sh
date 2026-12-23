#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

printf '\nARM64 coverage: hello-world, including printf argument examples; remaining suites not yet ported.\n'
./hello/test.sh
./extern/test.sh

printf '\nARM64 tests completed successfully\n\n'
