#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
lean --version
for proof in ./*.lean; do
    lean -DautoImplicit=false -DwarningAsError=true "$proof"
done
python3 -B oracle.py
