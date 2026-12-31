#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B checks.py
if [[ ${1:-} == --full ]]; then
    python3 -B adjacent.py 50 | diff -u bare.txt -
fi
