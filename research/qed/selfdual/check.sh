#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
python3 -B replay.py
lean -DwarningAsError=true --run Series.lean | diff -u coefficients.csv -
lean -DwarningAsError=true Cutoff.lean
lean -DwarningAsError=true --run Pairing.lean
