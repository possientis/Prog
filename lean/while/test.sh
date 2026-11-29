#!/bin/sh
set -eu
CDPATH= cd -- "$(dirname -- "$0")"
printf '\ntesting while...\n\n'
make "$@"
./clean.sh
printf '\nwhile completed successfully\n'
