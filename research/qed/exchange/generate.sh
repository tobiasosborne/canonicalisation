#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work="$(mktemp -d ./.build.XXXXXXXX)"
trap 'rm -rf -- "$work"' EXIT
nice -n 12 "${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra -Werror -pedantic \
    -I../tables simplex.cpp -lgmpxx -lgmp -o "$work/simplex"
nice -n 12 python3 -B generate.py "$work/simplex" "$@"
