#!/bin/sh

set -e 
DIR=${HOME}/Prog/agda/plfa
cd "$DIR"
echo
echo "testing plfa..."

./clean.sh
trap './clean.sh' EXIT
make
./clean.sh
trap - EXIT

echo
echo 'All plfa tests completed successfully'
echo
