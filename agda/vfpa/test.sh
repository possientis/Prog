#!/bin/sh
# need to install agda

set -e 
DIR=${HOME}/Prog/agda/vfpa
cd "$DIR"
echo
echo "testing vfpa..."

./clean.sh
trap './clean.sh' EXIT
make
./clean.sh
trap - EXIT

echo
echo 'All vfpa tests completed successfully'
echo



