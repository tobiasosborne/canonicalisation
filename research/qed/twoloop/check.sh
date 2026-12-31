#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN="$(<../../../lean/lean-toolchain)"
python3 -B checks.py
lean -j1 -DwarningAsError=true Sunset.lean
