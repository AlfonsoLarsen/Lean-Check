#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
unset PYTHONOPTIMIZE
mkdir -p logs
{ lean --version; lake --version; python3 --version; } | tee logs/toolchain.log
lake build AI Star 2>&1 | tee logs/build.log
if grep -E '(warning:|error:)' logs/build.log; then exit 1; fi
lake env lean CheckAI.lean 2>&1 | tee logs/check-ai.log
python3 scripts/audit_ai.py | tee logs/audit-ai.log
lake env lean Verify.lean 2>&1 | tee logs/previous.log
python3 scripts/audit.py logs/previous.log | tee logs/audit-previous.log
python3 scripts/numerical_ai.py | tee logs/numerical-ai.log
python3 numerical_check.py | tee logs/numerical-previous.log
echo 'All checks passed.'
