#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
export ELAN_TOOLCHAIN="$(cat "$here/../../../lean/lean-toolchain")"
lean --version
for proof in Trace Projection Diagram; do
    lean -DwarningAsError=true "$here/$proof.lean"
done
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$here/../matching" && lean -o "$build/Matching.olean" Matching.lean)
LEAN_PATH="$build" lean -DwarningAsError=true "$here/Quartic.lean"
python3 -B -u "$here/check.py" "$@"
python3 -B -u "$here/right_angle.py" "$@"
