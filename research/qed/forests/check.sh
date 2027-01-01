#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=2
unset PYTHONOPTIMIZE
export ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
out="$(mktemp -d "$PWD/.check.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out"
lean --version
for proof in Coverage Contraction Slots Transport Ward Mass; do
    lean -DautoImplicit=false -DwarningAsError=true -o "$out/$proof.olean" "$proof.lean"
done
lean -DautoImplicit=false -DwarningAsError=true Audit.lean
python3 -Bu oracle.py
python3 -Bu counts.py
python3 -Bu operators.py
python3 -Bu prepared.py
