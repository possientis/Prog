#!/bin/sh

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
BUILD=$(mktemp -d "${TMPDIR:-/tmp}/libbitcoin-test.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

"$DIR/compile.sh" "$DIR/priv.cpp" -o "$BUILD/priv"
"$BUILD/priv"

echo '\nlibbitcoin test completed successfully\n'

