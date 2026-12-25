#!/bin/sh
set -e

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

trap 'rm -rf -- target; rm -f -- velocity.log' EXIT
# Unit tests parse and format local fixtures; do not contact Yahoo's service.
mvn -B --color=always clean install
mvn -B --color=always clean
rm -f -- velocity.log
trap - EXIT

printf '\nsimple-weather tests completed successfully (offline fixtures)\n\n'
