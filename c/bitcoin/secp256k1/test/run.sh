#!/bin/sh
set -e
if [ "${1:-}" != main ]; then
  echo "usage: sh $0 main" >&2
  exit 1
fi

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"
if ! pkg-config --exists libsecp256k1; then
  echo "Requires libsecp256k1 development files and pkg-config." >&2
  exit 1
fi

BUILD=$(mktemp -d "${TMPDIR:-/tmp}/secp256k1-test.XXXXXX")
trap 'rm -rf "$BUILD"' EXIT
trap 'exit 1' HUP INT TERM

# Keep assertions enabled; library options must follow the source files.
gcc -std=c11 -DCLONE=0 $(pkg-config --cflags libsecp256k1) \
  main.c test.c macro.t.c context.t.c callback.t.c ec_pubkey.t.c \
  ecdsa_signature.t.c nonce_function.t.c ec_seckey.t.c \
  -o "$BUILD/test" $(pkg-config --libs libsecp256k1)
"$BUILD/test"
