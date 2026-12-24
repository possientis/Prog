#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
BUILD=$(mktemp -d "${TMPDIR:-/tmp}/dlopen-test.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM
cd "$BUILD"
echo

# creating shared library which exposes function 'foo'
# defining a soname here for the sake of it, not actually using it
echo "creating shared library libfoo.so"
gcc -shared -fPIC -Wl,-soname,libfoo.so.1 -o libfoo.so "$DIR/foo.c"
echo

# compiling and linking program. Linker need not know about libfoo.so
echo "compiling and linking program"
gcc "$DIR/dlopen.c" -o dlopen -ldl
echo

# program opens shared library at runtime
echo "testing dynamic loading of libfoo.so"
./dlopen
echo

# testing cos(2)
echo "testing dynamic loading of cosine function"
gcc "$DIR/cosine.c" -o cosine -ldl
./cosine
echo

echo '\ndlopen test completed successfully\n'




