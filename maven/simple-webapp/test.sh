#!/bin/sh
set -e

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

trap 'rm -rf -- target' EXIT
mvn -B --color=always clean install
test -s target/simple-webapp.war
mvn -B --color=always clean
trap - EXIT

printf '\nsimple-webapp WAR build completed successfully (no HTTP test)\n\n'
