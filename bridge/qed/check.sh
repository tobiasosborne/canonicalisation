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

# The two builds share nothing. Let both finish before reporting a failure.
cargo build --locked --release --quiet --example qed --example qed_chords --example answer & rust=$!
(cd lean && lake build --quiet canon-qed-check canon-qed-chords-check canon-answer-check >&2) & lean=$!
failed=0
wait "$rust" || failed=1
wait "$lean" || failed=1
(( failed == 0 )) || { echo "a build failed" >&2; exit 1; }

build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export ELAN_TOOLCHAIN="$(cat lean/lean-toolchain)" LEAN_PATH="$PWD/lean/.lake/build/lib/lean:$build"
(cd research/qed/labelled && lean -DwarningAsError=true -o "$build/Diagram.olean" Diagram.lean)
lean -DwarningAsError=true -o "$build/Partition.olean" bridge/qed/Partition.lean
lean -DwarningAsError=true -o "$build/Signed.olean" bridge/qed/Signed.lean
python3 -B -u bridge/qed/bridge.py "${mode[@]}"
