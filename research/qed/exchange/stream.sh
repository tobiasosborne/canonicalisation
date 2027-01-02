#!/usr/bin/env bash
# Generate the crossed rows again and compare each with matching/streamed.csv.
# usage: stream.sh [ORDER...]   default: all 49 orders, about 75 minutes
set -euo pipefail
cd -- "$(dirname -- "$0")"
(( $# )) || set -- {2..50}
bash generate.sh "$@" | python3 -B stream.py "$@"
