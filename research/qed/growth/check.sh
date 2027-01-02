#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
unset PYTHONOPTIMIZE
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export LEAN_PATH="$scratch"
lean -DautoImplicit=false -DwarningAsError=true -o "$scratch/Bounds.olean" Bounds.lean
python3 -B ratios.py --check
python3 -B ratios.py --lean | lean -DautoImplicit=false -DwarningAsError=true --stdin
python3 -B checks.py
python3 -B audit.py
