#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
lean --version
lean -DwarningAsError=true Background.lean
python3 -B checks.py "$@"
