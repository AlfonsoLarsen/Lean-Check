#!/usr/bin/env bash
# Rebuild, replay every local module and independently check the named proof closures.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
export LC_ALL=C
mkdir -p local-checks
log=local-checks
sources=(PolySeam.lean PolySeam/*.lean)
if grep -nwE 'sorry|admit|axiom|unsafe|native_decide|implemented_by|trustCompiler|set_option|sorryAx|run_tac|run_cmd' "${sources[@]}"; then
  echo 'Source audit failed' >&2
  exit 1
fi
lean --version | tee "$log/version.log"
if [[ "${SKIP_CACHE:-0}" != 1 ]]; then
  mapfile -t imports < <(awk '/^public import Mathlib\./ {print $3}' "${sources[@]}" | sort -u)
  lake exe cache get "${imports[@]}" >"$log/cache.log" 2>&1 || { tail -c 1800 "$log/cache.log"; exit 1; }
fi
mapfile -t roots < <(awk '/^#print axioms / {print $3}' "${sources[@]}" | sort -u)
printf '%s\n' "${roots[@]}" >"$log/roots.txt"
targets=()
for f in "${sources[@]}"; do
  name="${f%.lean}"
  targets+=("${name//\//.}")
done
lake build "${targets[@]}" >"$log/build.log" 2>&1 || { tail -80 "$log/build.log"; exit 1; }
tail -1 "$log/build.log"
if grep -E 'sorryAx|warning:|error:' "$log/build.log"; then exit 1; fi
# Explicitly reprint all audited axioms after the build, even on a cache hit.
{ echo 'import PolySeam'; printf '#print axioms %s\n' "${roots[@]}"; } >"$log/Audit.lean"
lake env lean "$log/Audit.lean" >"$log/axioms.log" 2>&1 || { cat "$log/axioms.log"; exit 1; }
for root in "${roots[@]}"; do
  grep -Fxq "'$root' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log/axioms.log" ||
    { echo "Unexpected dependencies for $root"; cat "$log/axioms.log"; exit 1; }
done
echo "PASS standard axioms (${#roots[@]} declarations)"
# Get the pinned project environment just once for all the following commands.
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
leanbin="$(lean --print-prefix)/bin"
# A module prefix includes every submodule. One worker limits peak memory.
LEAN_NUM_THREADS=1 "$leanbin/leanchecker" -v PolySeam >"$log/replay.log" 2>&1 ||
  { tail -30 "$log/replay.log"; exit 1; }
for name in "${targets[@]}"; do
  grep -Fxq "replaying $name" "$log/replay.log" || { echo "Missing replay for $name"; exit 1; }
done
echo "PASS leanchecker (${#targets[@]} modules)"
"$leanbin/leanexport" PolySeam -- "${roots[@]}" 2>"$log/export.log" |
  "$leanbin/nanoda_bin" nanoda.json >"$log/nanoda.log" 2>&1 ||
    { tail -20 "$log/export.log" "$log/nanoda.log"; exit 1; }
grep -E '^Checked [1-9][0-9]* declarations with no errors' "$log/nanoda.log"
for root in PolySeam.polynomialConcat_independent PolySeam.polynomialConcat_measure PolySeam.polynomialConcat_measure_effective PolySeam.effectiveK_pos PolySeam.polynomialConcat_measure_power PolySeam.SquareTriangle.measure_power; do
  grep -Fq "theorem $root " "$log/nanoda.log" || { echo "Missing result $root"; exit 1; }
done
echo 'PASS Nanoda'
lean Run.lean >"$log/examples.log" 2>&1 || { cat "$log/examples.log"; exit 1; }
cat "$log/examples.log"
if [[ -f audit/examples.log ]]; then
  diff -u audit/examples.log "$log/examples.log"
  echo 'PASS comparison with recorded examples'
fi
