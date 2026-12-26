#!/usr/bin/env bash
# Run a single Lake project or the complete collection, in numerical order.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

usage() {
  echo "Usage: bash verify.sh {1..12|01..09|all}"
}
if [[ $# -ne 1 ]]; then usage >&2; exit 2; fi
case "$1" in
  -h|--help) usage; exit 0 ;;
  all) notes=(01 02 03 04 05 06 07 08 09 10 11 12) ;;
  [1-9]) notes=("0$1") ;;
  0[1-9]|1[012]) notes=("$1") ;;
  *) usage >&2; exit 2 ;;
esac

for cmd in lake lean python3 git sha256sum diff grep tee; do
  command -v "$cmd" >/dev/null || { echo "Missing prerequisite: $cmd" >&2; exit 1; }
done
python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3,10) else "Requires Python 3.10 or newer.")'

# Compare only the axiom reports, avoiding differences in pretty printing.
check_reports() {
  local src=$1 expected=$2
  local output="local-checks/${src%.lean}"
  lake env lean "$src" 2>&1 | tee "$output.txt"
  grep 'depends on axioms' "$expected" > "$output.expected"
  grep 'depends on axioms' "$output.txt" > "$output.actual"
  diff -u "$output.expected" "$output.actual"
}

verify_note() (
  cd "notes/$1"
  printf '\n=== Note %s (%s) ===\n' "$1" "$(cat lean-toolchain)"
  if [[ "$1" != 12 ]]; then lake exe cache get; fi
  case "$1" in
    01)
      mkdir -p local-checks
      check_reports FibonacciProof.lean expected-output.txt
      ;;
    02)
      mkdir -p local-checks
      lake build Lambert
      check_reports Verificar.lean audit/axioms.txt
      check_reports Lambert_Costuras.lean audit/standalone.txt
      python3 check_example.py
      ;;
    03|04) bash check.sh ;;
    05) bash check_ai.sh ;;
    06)
      REPLAY=1 bash check.sh
      lake env lean extras/CheckArticle.lean
      ;;
    07)
      bash verify.sh
      lake env lean extras/PaperChecks.lean
      lake env lean extras/IndexChecks.lean
      ;;
    08|09|10|11) bash verify.sh ;;
    12)
      sha256sum -c SHA256SUMS
      bash verify.sh
      python3 check_pair.py > local-checks/python.log
      diff -u audit/python.log local-checks/python.log
      ;;
  esac
  printf 'PASS: Note %s\n' "$1"
)

for note in "${notes[@]}"; do verify_note "$note"; done
