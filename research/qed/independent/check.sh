#!/usr/bin/env bash
# Four parts that do not depend on each other. Every exit status is collected.
set -euo pipefail
(( $# == 0 )) || { echo "usage: $0" >&2; exit 2; }
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
export ELAN_TOOLCHAIN PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
lean --version
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

algebra() {
    lean -DwarningAsError=true Masters.lean
    lean -DwarningAsError=true Moments.lean
    python3 -B replay.py --faces > "$scratch/faces.lean"
    lean -DwarningAsError=true "$scratch/faces.lean"
}
residues() {
    python3 -B replay.py --residues > "$scratch/residues.lean"
    lean -DwarningAsError=true "$scratch/residues.lean"
}
audit() { python3 -B audit.py; }
mutations() { python3 -B checks.py; }

parts=(algebra residues audit mutations)
jobs=()
for part in "${parts[@]}"; do
    # A fresh shell keeps errexit active inside the function.
    ( set -e; "$part" ) > "$scratch/$part.log" 2>&1 &
    jobs+=("$!")
done
status=0
for i in "${!parts[@]}"; do
    wait "${jobs[i]}" || { status=1; echo "FAILED: ${parts[i]}" >&2; }
    cat "$scratch/${parts[i]}.log"
done
(( status == 0 )) && echo 'Independent reconstruction passed'
exit "$status"
