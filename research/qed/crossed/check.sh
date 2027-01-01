#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if (( $# > 1 )) || [[ $# -eq 1 && "$1" != --full && "$1" != --extended ]]; then
    echo "usage: $0 [--full|--extended]" >&2
    exit 2
fi
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
export ELAN_TOOLCHAIN
lean --version
if [[ $# -eq 1 ]]; then
    # Integrate all 49 four-dimensional rows again while the other checks
    # run. This takes about three minutes and 600 MB on its own core.
    nice -n 12 python3 -B bulk/table.py --check &
    table=$!
    trap 'kill "$table" 2>/dev/null || true' EXIT
fi
python3 -B replay.py | lean -DwarningAsError=true --stdin
lean -DwarningAsError=true Banana.lean
python3 -B checks.py
python3 -B banana_checks.py
python3 -B table.py --check
lean -DwarningAsError=true bulk/Bulk.lean
case "${1:-}" in
    "") replay=6 ;;
    --full) replay=8 ;;
    --extended) replay=12 ;;
esac
nice -n 12 python3 -B bulk/fast_checks.py "$replay"
nice -n 12 python3 -B bulk/compare_checks.py
nice -n 12 python3 -B bulk/compare.py
if [[ $# -eq 1 ]]; then
    wait "$table"
    trap - EXIT
fi
