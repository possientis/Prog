#!/bin/sh
set -e

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

trap 'rm -rf -- target simple-command/target simple-model/target simple-weather/target simple-persist/target simple-webapp/target' EXIT
mvn -B --color=always clean install
mvn -B --color=always clean
rm -rf -- simple-webapp/target
trap - EXIT

printf '\nparent reactor build completed successfully (no runtime tests)\n\n'
