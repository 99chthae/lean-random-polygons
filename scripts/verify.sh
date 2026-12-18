#!/usr/bin/env bash
# The inner script builds into a fresh directory, even if lake build has run.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
log=$(mktemp)
trap 'rm -f "$log"' EXIT
bash scripts/check-geometry.sh 2>&1 | tee "$log"
python3 scripts/check-coverage.py "$log"
python3 scripts/check-milestone.py "$log"
