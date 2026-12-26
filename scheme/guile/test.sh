#!/bin/sh
# Requires guile-2.2-dev, gcc and pkg-config.

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
BUILD=$(mktemp -d "${TMPDIR:-/tmp}/guile-test.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT

# Guile modules follow their module-name directory layout. Keep these
# links and the native library local to this run, not under /usr.
mkdir "$BUILD/foo" "$BUILD/math"
ln -s "$DIR/bar-module.scm" "$BUILD/foo/bar-module.scm"
ln -s "$DIR/bessel.scm" "$BUILD/math/bessel.scm"
export GUILE_LOAD_PATH="$BUILD${GUILE_LOAD_PATH:+:$GUILE_LOAD_PATH}"
export LTDL_LIBRARY_PATH="$BUILD${LTDL_LIBRARY_PATH:+:$LTDL_LIBRARY_PATH}"
export GUILE_AUTO_COMPILE=0
cd "$BUILD"

echo
echo "testing simple guile call ..."
guile -s "$DIR/hello.scm"
echo

echo "testing creation of guile executable from c source ..."
GUILE_CFLAGS=$(pkg-config --cflags guile-2.2)
GUILE_LIBS=$(pkg-config --libs guile-2.2)
gcc -c "$DIR/simple-guile.c" $GUILE_CFLAGS
gcc simple-guile.o $GUILE_LIBS
echo

echo "running custom executable ..."
./a.out -s "$DIR/hello.scm"
echo

echo "testing extension of guile from custom shared library ..."
gcc $GUILE_CFLAGS -shared -o libguile-bessel.so \
    -fPIC "$DIR/bessel.c" $GUILE_LIBS -lm
guile -s "$DIR/bessel1.scm"
echo

echo "testing calling guile as simple batch ..."
"$DIR/guile.scm"
echo

echo "testing use of library module ..."
(cd "$DIR" && guile -s pipe.scm)
echo

echo "testing use of custom module ..."
guile -s "$DIR/test-module.scm"
echo

echo "testing use of module created from shared library ..."
guile -s "$DIR/test-bessel.scm"
echo

printf '\nguile tests completed successfully\n\n'
