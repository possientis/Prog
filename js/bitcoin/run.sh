#!/bin/sh
set -e

BITCOINJ_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
RHINO_JAR=${RHINO_JAR:-/usr/share/java/rhino.jar}
if [ ! -r "$RHINO_JAR" ]; then
  echo "Missing Rhino engine: $RHINO_JAR (install librhino-java)" >&2
  exit 1
fi
for jar in "$BITCOINJ_DIR"/lib/*.jar; do
  if [ ! -r "$jar" ]; then
    echo "Missing bitcoinj dependency: $jar" >&2
    exit 1
  fi
done

# Keep JavaScript-to-Java integration; Node.js cannot load these Java classes.
exec java -cp "$RHINO_JAR:$BITCOINJ_DIR/lib/*" \
  org.mozilla.javascript.tools.shell.Main "$@"
