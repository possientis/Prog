#!/bin/sh
# Requires Maven and JDK 11 or later.
set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

./simple/test.sh
./simple-weather/test.sh
./simple-webapp/test.sh
./simple-parent/test.sh
./parent/test.sh

printf '\nAll maven tests completed successfully\n\n'
