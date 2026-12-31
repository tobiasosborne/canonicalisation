#!/usr/bin/env bash
# Keep the analytic verification separate from the library's release targets.
set -euo pipefail
cd -- "$(dirname -- "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
case "${1:---full}" in
    --matching) exec bash matching/check.sh ;;
    --full) ;;
    *) echo "usage: $0 [--matching|--full]" >&2; exit 2 ;;
esac
for part in forests selfdual twoloop background masters series matching; do
    printf '\n== %s ==\n' "$part"
    bash "$part/check.sh"
done

# Recompute the exact d-dependent master coefficients and replay each input
# term by a second, truncated route. The matching checks above also compare
# the saved Laurent results to the independent position-space predictions.
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
for n in 2 3; do
    echo "Replaying both momentum reductions at n=$n"
    input="background/z$n.json"
    expected="masters/z$n.first.json"
    python3 -B masters/evaluate.py "$input" > "$scratch/actual.json"
    cmp "$expected" "$scratch/actual.json"
    python3 -B masters/replay.py "$input" "$expected"
done
echo "Rebuilding position-space predictions"
python3 -B series/predictions.py 2 3 4
echo "All analytic checks passed."
