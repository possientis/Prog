#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
BUILD=$(mktemp -d "${TMPDIR:-/tmp}/gcov-test.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM
cd "$BUILD"
echo
echo "testing gcov..."
echo

# generates *.gcno files
gcc --coverage -c "$DIR/coverage.c" -o coverage.o
gcc --coverage coverage.o -o coverage

# generates *.gcda files
./coverage > /dev/null

# generates *.gcov files
gcov -o . "$DIR/coverage.c" > /dev/null

cat coverage.c.gcov

echo '\ntest completed successfully\n'




