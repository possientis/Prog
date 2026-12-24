#!/bin/sh

set -e
PREFIX=${LIBBITCOIN_PREFIX:-"$HOME/.local/libbitcoin"}
if [ -n "${LIBBITCOIN_PREFIX:-}" ] || ! pkg-config --exists libbitcoin-system; then
  export PKG_CONFIG_PATH="$PREFIX/lib/pkgconfig${PKG_CONFIG_PATH:+:$PKG_CONFIG_PATH}"
fi

if ! pkg-config --exists libbitcoin-system; then
  echo "Requires libbitcoin-system (v4) and pkg-config." >&2
  echo "Set LIBBITCOIN_PREFIX or PKG_CONFIG_PATH for a custom installation." >&2
  exit 1
fi

CPPFLAGS=$(pkg-config --cflags libbitcoin-system)
LIBS=$(pkg-config --libs libbitcoin-system)
LIBDIR=$(pkg-config --variable=libdir libbitcoin-system)

# Match the release library's template ABI; priv.cpp re-enables its assertions.
# Find shared libraries without requiring LD_LIBRARY_PATH shell exports.
exec "${CXX:-g++}" -std=c++20 $CPPFLAGS "$@" -DNDEBUG \
  -Wl,-rpath,"$LIBDIR" $LIBS

