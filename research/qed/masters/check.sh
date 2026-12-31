#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
export PYTHONDONTWRITEBYTECODE=1
python3 oracle.py
lean -DwarningAsError=true Masters.lean
python3 finite.py | lean -DwarningAsError=true --stdin
