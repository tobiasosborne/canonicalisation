#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
export ELAN_TOOLCHAIN
lean --version
python3 -B replay.py | lean -DwarningAsError=true --stdin
lean -DwarningAsError=true Banana.lean
python3 -B checks.py
python3 -B banana_checks.py
python3 -B table.py --check
