#!/usr/bin/env bash
# Build the existing Lean verifier outside the checkout and replay both channels.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
export ELAN_TOOLCHAIN="$(cat "$here/../../../lean/lean-toolchain")"
dir=$(cd -- "${1:?expected the output directory from --emit}" && pwd)
case "${2-}" in
  "") stems=(z2 mixed normal) ;;
  --normal) stems=(normal) ;;
  *) echo 'expected optional --normal' >&2; exit 1 ;;
esac
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$here"/../masters/Masters.lean "$here"/../ibpcert/*.lean "$work/"
cd -- "$work"
export LEAN_PATH=.
for module in Masters Polynomial Indices IBP Mixed Rules Flow Replay Main; do
    lean -o "$module.olean" -c "$module.c" "$module.lean"
    leanc -O1 -c "$module.c" -o "$module.o"
done
leanc -o verify ./*.o
for stem in "${stems[@]}"; do
  echo "$stem"
  for channel in AABB ABAB; do
    run=(./verify "$dir/$stem.json" "$dir/$stem.first.json" "$channel")
    "${run[@]}" --graph | python3 -B "$here/../ibpcert/scales.py" > scale.json
    "${run[@]}" scale.json
  done
done
