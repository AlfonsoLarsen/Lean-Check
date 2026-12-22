#!/usr/bin/env bash
# Reuse the pinned Note VII environment without changing any of its files.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p .lake/powers
stage="$PWD/.lake/powers"
cp ../notes/07/{lean-toolchain,lake-manifest.json} "$stage/"
base=(Blocks Core Digits DecimalIsolation DecimalPair SignedPair WindowCore Choice Gap)
for name in "${base[@]}"; do cp "../notes/07/$name.lean" "$stage/"; done
if grep -nwE 'sorry|admit|axiom|unsafe|native_decide|implemented_by|trustCompiler|set_option' ./*.lean; then
    exit 1
fi
cp ./*.lean "$stage/"
head -n 7 ../notes/07/lakefile.toml | sed '/^defaultTargets/d' > "$stage/lakefile.toml"
targets=()
for f in ./*.lean; do
    name=$(basename "$f" .lean)
    targets+=("$name")
done
cd "$stage"
for name in "${base[@]}" "${targets[@]}"; do
    printf '[[lean_lib]]\nname = "%s"\n' "$name" >>lakefile.toml
done
lean --version
lake exe cache get >cache.log 2>&1 || { tail -c 1800 cache.log; exit 1; }
lake build "${targets[@]}" 2>&1 | tee build.log
if grep -E 'sorryAx|^warning:|^error:' build.log; then exit 1; fi
for name in "${targets[@]}"; do
    lake env leanchecker -v "$name" >"$name.check.log" 2>&1 || { tail -40 "$name.check.log"; exit 1; }
    echo "PASS: leanchecker $name"
done
echo "PASS: ${#targets[@]} integer-power modules"
