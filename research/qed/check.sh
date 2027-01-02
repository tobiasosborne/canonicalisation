#!/usr/bin/env bash
# The research build is intentionally independent of the library release.
set -euo pipefail
cd -- "$(dirname -- "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

usage() {
    echo "usage: $0 [--matching|--quick|--full|--extended]" >&2
    exit 2
}

(( $# <= 1 )) || usage
mode=${1:---full}
case "$mode" in
    --matching) exec bash matching/check.sh ;;
    --quick|--full|--extended) ;;
    *) usage ;;
esac

run_part() {
    local part=$1
    shift
    printf '\n== %s %s ==\n' "$part" "$*"
    bash "$part/check.sh" "$@"
}

level=()
[[ $mode == --quick ]] || level=("$mode")
for part in forests selfdual twoloop worldline series; do run_part "$part"; done
for part in crossed subtraction; do run_part "$part" "${level[@]}"; done
for part in matching growth independent; do run_part "$part"; done

if [[ $mode == --quick ]]; then
    run_part labelled --quick
else
    saved=$(mktemp -d)
    trap 'rm -rf -- "$saved"' EXIT
    run_part labelled --emit "$saved/inputs"
    bash labelled/certify.sh "$saved/inputs"
    for stem in mixed normal; do
        python3 -B masters/replay.py "$saved/inputs/$stem.json" "labelled/inputs/$stem.first.json"
    done
fi

case "$mode" in
    --quick)
        for part in adjacent exchange background masters; do run_part "$part"; done
        run_part tables
        run_part ibpcert 2
        ;;
    --full)
        run_part adjacent --full
        run_part exchange --full
        run_part tables
        run_part background --full
        run_part masters background/z{2,3}.json
        run_part ibpcert 2 3
        python3 -B matching/bridge.py --regenerate 2 3 4
        ;;
    --extended)
        run_part adjacent --full
        run_part exchange --regenerate
        run_part tables --full
        run_part background --full --extended
        run_part masters background/z{2,3,4}.json
        run_part ibpcert 2 3 4
        python3 -B matching/bridge.py --regenerate
        ;;
esac
echo "Analytic checks passed ($mode)."
