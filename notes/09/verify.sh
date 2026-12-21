#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
mkdir -p local-checks
lean --version | tee local-checks/version.txt
lake build Rows.Independence 2>&1 | tee local-checks/build.txt
lake env lean Rows.lean 2>&1 | tee local-checks/audit.txt
grep 'depends on axioms' local-checks/audit.txt > local-checks/axioms.txt
diff -u audit/axioms.txt local-checks/axioms.txt
lake env leanchecker --verbose Rows 2>&1 | tee local-checks/replay.txt
python3 controls.py | tee local-checks/controls.txt
diff -u audit/controls.txt local-checks/controls.txt
