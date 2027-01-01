#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if (( $# > 1 )) || [[ $# -eq 1 && "$1" != --full && "$1" != --extended ]]; then
    echo "usage: $0 [--full|--extended]" >&2
    exit 2
fi
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
nice -n 12 lean -DwarningAsError=true Subtraction.lean
nice -n 12 lean -DwarningAsError=true Corner.lean
nice -n 12 lean -DwarningAsError=true Bulk.lean
nice -n 12 python3 -B checks.py
nice -n 12 python3 -B bulk_checks.py "$@"
