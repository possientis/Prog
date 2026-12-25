#!/bin/sh
set -e

BITCOINJ_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
BITCOINJ_JARS=
for jar in "$BITCOINJ_DIR"/lib/*.jar; do
  if [ ! -f "$jar" ]; then
    echo "Missing bitcoinj dependency: $jar" >&2
    exit 1
  fi
  BITCOINJ_JARS="${BITCOINJ_JARS:+$BITCOINJ_JARS:}$jar"
done

exec javac -Xlint:deprecation,unchecked -cp "$BITCOINJ_JARS" \
  -sourcepath "$BITCOINJ_DIR" "$@"
