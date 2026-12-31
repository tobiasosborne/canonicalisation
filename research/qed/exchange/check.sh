#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
export ELAN_TOOLCHAIN
lean --version
lean -DwarningAsError=true Exchange.lean
python3 -B checks.py "$@"
