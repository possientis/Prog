#!/bin/sh
set -e

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
"$DIR/run.sh" "$DIR/test.js"

printf '\nJavaScript bitcoinj test completed successfully\n\n'
