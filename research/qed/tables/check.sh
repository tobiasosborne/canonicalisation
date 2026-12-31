#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
if (( $# > 1 )); then echo "usage: check.sh [--full]" >&2; exit 2; fi
case "${1:-}" in
    "") degree=12 ;;
    --full) degree=204 ;;
    *) echo "usage: check.sh [--full]" >&2; exit 2 ;;
esac
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
export ELAN_TOOLCHAIN
nice -n 12 lean -DwarningAsError=true Moments.lean
nice -n 12 "${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra -Werror -pedantic \
    check.cpp -lgmpxx -lgmp -o "$work/check"
nice -n 12 "$work/check" "$degree" > "$work/rows"
nice -n 12 python3 -B checks.py < "$work/rows"
nice -n 12 python3 -B modular.py "$degree" < "$work/rows"
