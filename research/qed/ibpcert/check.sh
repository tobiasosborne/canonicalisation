#!/usr/bin/env bash
# Build the proved checker with the repository toolchain. No Lake packages.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
export ELAN_TOOLCHAIN="$(cat ../../../lean/lean-toolchain)"
export PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=0
export LEAN_PATH="$PWD/build"
mkdir -p build
objects=()
for m in Masters Polynomial Indices IBP Mixed Rules Flow Replay Main; do
    root=.
    if [[ $m == Masters ]]; then root=../masters; fi
    lean -DwarningAsError=true -R "$root" -o "build/$m.olean" -c "build/$m.c" "$root/$m.lean"
    leanc -O2 -c -o "build/$m.o" "build/$m.c"
    objects+=("build/$m.o")
done
leanc -o build/replay "${objects[@]}"
for m in Order Examples; do
    lean -DwarningAsError=true -o "build/$m.olean" "$m.lean"
done
lean -DwarningAsError=true --stdin <<'LEAN'
import Order
import Examples
#print axioms Cert.replay_sound
#print axioms Cert.replay_channels
#print axioms Cert.replay_order
#print axioms Cert.replay_coverage
#print axioms Cert.Examples.accepted
LEAN
python3 tests.py
if [[ $# == 0 ]]; then set -- 2 3 4; fi
for n in "$@"; do
    case "$n" in
        2|3|4) ;;
        *) echo "usage: $0 [2] [3] [4]" >&2; exit 2 ;;
    esac
    claim=../masters/z$n.first.json
    digest=../masters/z$n.first.sha256
    if [[ $n == 4 && ! -e $claim ]]; then
        # The eight-photon claim landed on the research branch after this fork.
        revision=b8a78bc377b23635b1f72e20f002d86170b2383b
        claim=build/z4.first.json
        digest=build/z4.first.sha256
        git show "$revision:research/qed/masters/z4.first.json" > "$claim"
        git show "$revision:research/qed/masters/z4.first.sha256" > "$digest"
    fi
    (cd ../background && sha256sum --check -) < "$digest"
    for key in AABB ABAB; do
        echo "Replaying z$n $key"
        build/replay "../background/z$n.json" "$claim" "$key" "hints/z$n.$key.json"
    done
done
