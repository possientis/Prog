#!/bin/sh
set -e

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

trap 'rm -rf -- target' EXIT
mvn -B --color=always clean install
output=$(java -cp target/simple-1.0-SNAPSHOT.jar org.sonatype.mavenbook.App)
printf '%s\n' "$output"
if [ "$output" != 'Hello World!' ]; then
  echo "Unexpected simple application output" >&2
  exit 1
fi
mvn -B --color=always clean
trap - EXIT

printf '\nsimple test completed successfully\n\n'
