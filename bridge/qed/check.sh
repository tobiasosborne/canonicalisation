#!/usr/bin/env bash
# Optional. This check needs the library and research/qed. Neither needs it.
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

case "${1:---quick}" in
    --quick) mode=() ;;
    --full) mode=(--full) ;;
    *) echo "usage: $0 [--quick|--full]" >&2; exit 2 ;;
esac
(( $# <= 1 )) || { echo "expected at most one option" >&2; exit 2; }

# The two builds share nothing.
cargo build --locked --release --quiet --example qed --example qed_chords --example answer & rust=$!
(cd lean && lake build canon-qed-check canon-qed-chords-check canon-answer-check >/dev/null) & lean=$!
wait "$rust"
wait "$lean"

build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export ELAN_TOOLCHAIN="$(cat lean/lean-toolchain)" LEAN_PATH="$PWD/lean/.lake/build/lib/lean:$build"
(cd research/qed/labelled && lean -o "$build/Diagram.olean" Diagram.lean)
lean -DwarningAsError=true -o "$build/Partition.olean" bridge/qed/Partition.lean
python3 -B -u bridge/qed/bridge.py "${mode[@]}"
