#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
export ELAN_TOOLCHAIN
lean --version
lean -DwarningAsError=true Exchange.lean
lean -DwarningAsError=true Faces.lean
lean -DwarningAsError=true Simplex.lean
hundred=no
if [[ ${1:-} == --hundred ]]; then
    hundred=yes
    shift
fi
nice -n 12 python3 -B checks.py "$@"
work="$(mktemp -d ./.build.XXXXXXXX)"
trap 'rm -rf -- "$work"' EXIT
nice -n 12 "${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra -Werror -pedantic \
    -I../tables simplex.cpp -lgmpxx -lgmp -o "$work/simplex"
nice -n 12 python3 -B simplex_checks.py "$work/simplex"
if [[ $hundred == yes ]]; then
    nice -n 12 python3 -B hundred.py "$work/simplex"
fi
