#!/bin/sh
set -e

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

trap 'rm -rf -- target simple-weather/target simple-webapp/target; rm -f -- simple-weather/velocity.log' EXIT
mvn -B --color=always clean install
test -s simple-webapp/target/simple-webapp.war
mvn -B --color=always clean
rm -f -- simple-weather/velocity.log
trap - EXIT

printf '\nsimple-parent tests and WAR build completed successfully\n\n'
