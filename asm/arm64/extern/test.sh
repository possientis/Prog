#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

BUILD=$(mktemp -d "${TMPDIR:-.}/asm-extern.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

# Share the callers and helpers with the x86 suite; keep assertions enabled.
for kind in quad dword word byte
do
  as -o "$BUILD/${kind}ASMFunction.o" "${kind}ASMFunction.s"

  g++ -Wall -Wextra -Werror "../../64bits/extern/$kind.cpp" \
    "../../64bits/extern/${kind}Function.cpp" "$BUILD/${kind}ASMFunction.o" \
    -o "$BUILD/${kind}_cpp"
  "$BUILD/${kind}_cpp"

  gcc -Wall -Wextra -Werror "../../64bits/extern/$kind.c" \
    "../../64bits/extern/${kind}Function.c" "$BUILD/${kind}ASMFunction.o" \
    -o "$BUILD/${kind}_c"
  "$BUILD/${kind}_c"
done

printf '\nARM64 extern tests completed successfully\n\n'
