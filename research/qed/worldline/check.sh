#!/usr/bin/env bash
# The producer and local oracle use only the Python standard library.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
export ELAN_TOOLCHAIN="$(<../../../lean/lean-toolchain)"
unset PYTHONOPTIMIZE
lean -j1 -DwarningAsError=true Worldline.lean
python3 -B checks.py
