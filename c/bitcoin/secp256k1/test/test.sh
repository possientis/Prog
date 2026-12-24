#!/bin/sh

set -e 
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

echo
echo "testing main secp256k1 library..."
sh run.sh main
echo

echo
echo "Legacy cloned secp256k1 library is not tested."
echo

echo
echo "All secp256k1 tests completed successfully"
echo




