#!/bin/sh
set -e

BITCOINJ_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
BITCOINJ_JARS=
for jar in "$BITCOINJ_DIR"/lib/*.jar; do
  if [ ! -f "$jar" ]; then
    echo "Missing bitcoinj dependency: $jar" >&2
    exit 1
  fi
  BITCOINJ_JARS="$BITCOINJ_JARS$jar:"
done

# test.sh supplies its freshly built, test-local JNI adapter and classes.
NATIVE_DIR=${BITCOINJ_NATIVE_DIR:-$BITCOINJ_DIR/lib}
CLASSES=${BITCOINJ_CLASSES:-.}
exec java -Djava.library.path="$NATIVE_DIR" -cp "$BITCOINJ_JARS$CLASSES" "$@"
