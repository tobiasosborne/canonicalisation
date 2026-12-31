#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
unset PYTHONOPTIMIZE
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
export LEAN_PATH="$scratch"
for proof in Identity Bridge; do
    lean -DautoImplicit=false -DwarningAsError=true -o "$scratch/$proof.olean" "$proof.lean"
done
python3 -B bridge.py --lean | lean -DwarningAsError=true --stdin
python3 -B bridge.py
for proof in OnShell Matching Periods; do
    lean -DautoImplicit=false -DwarningAsError=true -o "$scratch/$proof.olean" "$proof.lean"
done
python3 -B sequence.py --check
python3 -B sequence.py --lean | lean -DautoImplicit=false -DwarningAsError=true --stdin
python3 -B checks.py
for n in 2 3 4 5 6 7 8; do
    python3 -B match.py "$n"
done
