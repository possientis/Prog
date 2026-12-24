#!/bin/sh

set -e 
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

./secp256k1/test.sh

echo '\nbitcoin tests completed successfully\n'




