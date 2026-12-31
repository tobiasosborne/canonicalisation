#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
nice -n 12 lean -DwarningAsError=true Subtraction.lean
nice -n 12 lean -DwarningAsError=true Corner.lean
nice -n 12 python3 -B checks.py
