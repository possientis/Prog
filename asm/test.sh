#!/bin/sh
# x86 tests need packages gcc-multilib and g++-multilib.

set -e
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

case $(uname -m) in
  x86_64)
    ./32bits/test.sh
    ./64bits/test.sh
    ;;
  aarch64)
    ./arm64/test.sh
    ;;
  *)
    printf 'Unsupported assembly test architecture: %s\n' "$(uname -m)" >&2
    exit 1
    ;;
esac

printf '\nAll assembly tests completed successfully\n\n'
