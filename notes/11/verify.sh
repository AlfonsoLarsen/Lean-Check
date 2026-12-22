#!/usr/bin/env bash
# Note XI: strict audit of the integer-power modules.
# Fails on any sorry, axiom, unsafe escape hatch, warning or sorryAx,
# then re-checks every module with the external kernel.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p local-checks
if grep -nwE 'sorry|admit|axiom|unsafe|native_decide|implemented_by|trustCompiler|set_option' ./*.lean; then
    exit 1
fi
targets=()
for f in ./*.lean; do targets+=("$(basename "$f" .lean)"); done
lean --version
lake exe cache get >local-checks/cache.log 2>&1 || { tail -c 1800 local-checks/cache.log; exit 1; }
lake build "${targets[@]}" 2>&1 | tee local-checks/build.log
if grep -E 'sorryAx|^warning:|^error:' local-checks/build.log; then exit 1; fi
for name in "${targets[@]}"; do
    lake env leanchecker -v "$name" >"local-checks/$name.check.log" 2>&1 \
        || { tail -40 "local-checks/$name.check.log"; exit 1; }
    echo "PASS: leanchecker $name"
done
echo "PASS: ${#targets[@]} modules in Note XI"
