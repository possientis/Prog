#!/bin/sh

set -e 
DIR=${HOME}/Prog/haskell/json
cd ${DIR}
echo

echo "testing json parsing..."

trap './clean.sh' EXIT

ghc -o a.out Unit-Test.hs
./a.out

echo '\ntest completed successfully\n'
