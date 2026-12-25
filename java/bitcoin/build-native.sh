#!/bin/sh
set -e

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
if [ "$#" -ne 1 ]; then
  echo "usage: sh build-native.sh OUTPUT_DIRECTORY" >&2
  exit 1
fi

pkg-config --exists libsecp256k1
JDK=${JAVA_HOME:-$(dirname "$(dirname "$(readlink -f "$(command -v javac)")")")}
LIBDIR=$(pkg-config --variable=libdir libsecp256k1)
mkdir -p "$1"

# The filename satisfies bitcoinj's loadLibrary("secp256k1"). Its distinct
# SONAME and the installed library's versioned SONAME keep them separate.
# pkg-config's compiler/linker flags intentionally undergo word splitting.
"${CC:-cc}" -std=c11 -O2 -fPIC -shared -Wall -Wextra -Werror \
  -I"$JDK/include" -I"$JDK/include/linux" \
  $(pkg-config --cflags libsecp256k1) \
  "$DIR/bitcoinj-test-jni.c" -o "$1/libsecp256k1.so" \
  -Wl,-soname,libbitcoinj-test-jni.so -Wl,-z,defs \
  -Wl,-rpath,"$LIBDIR" $(pkg-config --libs libsecp256k1)
