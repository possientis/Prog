#!/bin/sh
set -e

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

TMP_BASE=${TMPDIR:-${HOME}/.cache}
mkdir -p "$TMP_BASE"
BUILD=$(mktemp -d "$TMP_BASE/bitcoinj-test.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT

sh ./build-native.sh "$BUILD"
./compile.sh -d "$BUILD" Test_Main.java
BITCOINJ_NATIVE_DIR="$BUILD" BITCOINJ_CLASSES="$BUILD" ./run.sh Test_Main

printf '\nbitcoinj test completed successfully\n\n'
