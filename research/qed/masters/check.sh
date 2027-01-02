#!/usr/bin/env bash
set -euo pipefail
start=$PWD
cd "$(dirname "${BASH_SOURCE[0]}")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
export PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=0
python3 oracle.py
lean -DwarningAsError=true Masters.lean
python3 finite.py | lean -DwarningAsError=true --stdin
echo 'Lean IBP, replay and six saved Laurent claims passed'

# The magnetic four-photon input is regenerated each time and then replayed.
# The large original inputs of the self-dual field are optional arguments.
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
python3 ../background/generate.py 2 "$scratch/plane.json" --rank 2
for file in "$scratch/plane.json" "$@"; do
    [[ "$file" = /* ]] || file=$start/$file
    hash=$(sha256sum < "$file")
    case "${hash%% *}" in
        "$(cut -d' ' -f1 z2.first.sha256)") claim=z2.first.json ;;
        "$(cut -d' ' -f1 z3.first.sha256)") claim=z3.first.json ;;
        "$(cut -d' ' -f1 z4.first.sha256)") claim=z4.first.json ;;
        "$(cut -d' ' -f1 plane.first.sha256)") claim=plane.first.json ;;
        *) echo "Unknown input digest for $file" >&2; exit 1 ;;
    esac
    python3 evaluate.py "$file" | diff -u "$claim" -
    python3 replay.py "$file" "$claim"
done
