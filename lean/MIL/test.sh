#!/bin/bash
set -e
source "$HOME/.bash_aliases"
cd -- "$(dirname -- "$0")"
printf '\ntesting MIL...\n\n'
mil MIL.lean
printf '\nMIL completed successfully\n'
