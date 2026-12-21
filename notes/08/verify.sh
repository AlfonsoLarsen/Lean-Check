#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
lean --version | tee logs/toolchain.log
lake --version | tee -a logs/toolchain.log
git -C .lake/packages/mathlib rev-parse HEAD | tee -a logs/toolchain.log
grep -qx '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf' logs/toolchain.log
if grep -nEw 'sorry|admit|axiom|sorryAx|unsafe|native_decide|implemented_by|trustCompiler|set_option' ./*.lean Jose/*.lean >logs/scan.log; then
  cat logs/scan.log
  exit 1
fi
echo 'PASS. Source scan found no forbidden markers.' | tee -a logs/scan.log
filehash=$(sha256sum JosephusSeam.lean)
python3 join.py
test "$filehash" = "$(sha256sum JosephusSeam.lean)"
python3 verificar_josefo.py >logs/numerical.log
diff -u control_Josefo.txt logs/numerical.log
lake build Jose JosephusSeam >logs/build.log 2>&1 || { tail -60 logs/build.log; exit 1; }
if grep -Ei 'warning:|error:|sorryAx' logs/build.log; then exit 1; fi
lake env lean Audit.lean >logs/audit.log 2>&1 || { cat logs/audit.log; exit 1; }
lake env lean JosephusSeam.lean >logs/standalone.log 2>&1 || { tail -70 logs/standalone.log; exit 1; }
python3 check_axioms.py logs/audit.log logs/standalone.log
diff -u logs/audit.log logs/standalone.log
lake env leanchecker -v JosephusSeam >logs/checker.log 2>&1 || { tail -50 logs/checker.log; exit 1; }
echo 'PASS. leanchecker exited with status 0.' | tee -a logs/checker.log
head -6 logs/audit.log
echo 'PASS. Both layouts compiled and their audited dependencies agree.'
