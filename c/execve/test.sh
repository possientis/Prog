#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
BUILD=$(mktemp -d "${TMPDIR:-/tmp}/execve-test.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

gcc -std=c11 -Wall -Wextra -Werror "$DIR/execve.c" -o "$BUILD/execve"
gcc -std=c11 -Wall -Wextra -Werror "$DIR/myecho.c" -o "$BUILD/myecho"
cp "$DIR/script" "$BUILD/script"
chmod +x "$BUILD/script"
cd "$BUILD"
sh "$DIR/run.sh"

echo '\ntest completed successfully\n'
