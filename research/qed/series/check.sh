#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
export ELAN_TOOLCHAIN
lean --version
lean -DwarningAsError=true Kernel.lean
lean -DwarningAsError=true Reduction.lean
lean -DwarningAsError=true Borel.lean
lean -DwarningAsError=true Adjacent.lean
python3 -B test_kernel.py
python3 -B test_reduction.py
python3 -B shell.py
python3 -B adjacent.py
