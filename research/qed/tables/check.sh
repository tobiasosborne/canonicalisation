#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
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
for H in 2 3 4; do
    nice -n 12 "$work/check" "$H" "$degree" >> "$work/rows"
done
nice -n 12 python3 -B checks.py < "$work/rows"
nice -n 12 python3 -B modular.py "$degree" < "$work/rows"
