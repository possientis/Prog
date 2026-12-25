#!/bin/sh

set -e
DIR=${HOME}/Prog/haskell/Logic
cd "${DIR}"

rm -f Main
# Never follow directory symlinks: old points to the separately built logic2.
find -P . -type f \( -name '*.o' -o -name '*.hi' \) -delete
