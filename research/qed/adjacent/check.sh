#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
lean --version
lean -DwarningAsError=true Adjacent.lean
lean -DwarningAsError=true Radial.lean
lean -DwarningAsError=true Periods.lean
lean -DwarningAsError=true Replay.lean
python3 -B checks.py
if [[ ${1:-} == --full ]]; then
    python3 -B adjacent.py 50 | diff -u bare.txt -
    python3 -B replay.py
    python3 -B direct.py 7
fi
