#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
unset PYTHONOPTIMIZE
for proof in OnShell Matching; do
    lean -DautoImplicit=false -DwarningAsError=true "$proof.lean"
done
python3 -B checks.py
for n in 2 3 4; do
    python3 -B match.py "$n"
done
