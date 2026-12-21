#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
unset PYTHONOPTIMIZE
mkdir -p logs
{ lean --version; lake --version; python3 --version; git rev-parse HEAD 2>/dev/null || true; } |tee logs/versions.log
lake build F 2>&1 | tee logs/build.log
lake env lean Verify.lean 2>&1 | tee logs/axioms.log
if grep -Ei '(warning:|error:)' logs/build.log logs/axioms.log; then exit 1; fi
python3 audit.py | tee logs/audit.log
python3 exact.py | tee logs/exact.log
if [[ "${REPLAY:-1}" == 1 ]]; then
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose F AI Kepler Seam V2 Star 2>&1 | tee logs/replay.log
  echo "Kernel replay completed." | tee -a logs/replay.log
fi
