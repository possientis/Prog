#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-extern.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

as -o "$BUILD/quadASMFunction.o" quadASMFunction.s

# Share the callers and helpers with the x86 suite; keep assertions enabled.
g++ -Wall -Wextra -Werror ../../64bits/extern/quad.cpp \
  ../../64bits/extern/quadFunction.cpp "$BUILD/quadASMFunction.o" \
  -o "$BUILD/quad_cpp"
"$BUILD/quad_cpp"

gcc -Wall -Wextra -Werror ../../64bits/extern/quad.c \
  ../../64bits/extern/quadFunction.c "$BUILD/quadASMFunction.o" \
  -o "$BUILD/quad_c"
"$BUILD/quad_c"

printf '\nARM64 extern tests completed successfully (quad only)\n\n'
