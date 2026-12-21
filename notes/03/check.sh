#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
mkdir -p logs
{ lean --version; lake --version; } | tee logs/toolchain.log
lake build Seam 2>&1 | tee logs/build.log
if grep -E '(warning:|error:)' logs/build.log; then exit 1; fi
lake env lean Verify.lean 2>&1 | tee logs/axioms.log
python3 scripts/audit.py logs/axioms.log | tee logs/audit.log
python3 numerical_check.py | tee logs/example.log
