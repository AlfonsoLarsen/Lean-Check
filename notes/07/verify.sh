#!/usr/bin/env bash
# Use the pinned toolchain and dependencies. Run from a clean checkout.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
lean --version | tee logs/toolchain.log
lake --version >>logs/toolchain.log
if grep -nwE 'sorry|admit|axiom|unsafe|native_decide|implemented_by|trustCompiler|set_option' ./*.lean >logs/scan.log; then
  cat logs/scan.log
  exit 1
fi
echo 'PASS. No forbidden markers in the Lean sources.' >>logs/scan.log
orig="$(sha256sum SeamDigits.lean)"
python3 join.py
test "$orig" = "$(sha256sum SeamDigits.lean)"
python3 controls.py >logs/numerical.log
diff -u control_expected.txt logs/numerical.log
lake build Seam SeamDigits >logs/build.log 2>&1 || { tail -50 logs/build.log; exit 1; }
if grep -Ei 'warning:|error:|sorryAx' logs/build.log; then exit 1; fi
lake env lean Audit.lean >logs/audit.log 2>&1 || { cat logs/audit.log; exit 1; }
lake env lean SeamDigits.lean >logs/axioms.log 2>&1 || { tail -50 logs/axioms.log; exit 1; }
for item in audit axioms; do
    if grep -vE "^'[^']+' depends on axioms: \\[propext, Classical.choice, Quot.sound\\]$" "logs/$item.log"; then exit 1; fi
done
test "$(wc -l <logs/axioms.log)" = "$(grep -c '^#print axioms' SeamDigits.lean)"
test "$(wc -l <logs/audit.log)" = "5"
lake env leanchecker -v SeamDigits >logs/checker.log 2>&1
echo 'PASS. leanchecker exited with code 0.' >>logs/checker.log
cat logs/audit.log logs/checker.log
echo 'PASS. Rebuilt both layouts and checked the explicit statement.'
