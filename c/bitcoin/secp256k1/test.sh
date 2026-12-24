#!/bin/sh

set -e 
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

./test/test.sh
