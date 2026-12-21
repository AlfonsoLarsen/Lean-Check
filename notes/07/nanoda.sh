#!/usr/bin/env bash
# Run this script from inside the checked-out project after lake build SeamDigits.
set -euo pipefail
nanoda="$(lean --print-prefix)/bin/nanoda_bin"
test -x "$nanoda"
config='{"use_stdin":true,"pp_to_stdout":true,"num_threads":3,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"print_success_message":true}'
lake env leanexport SeamDigits -- Seam.polynomial_measure Seam.champernowne_besicovitch Seam.pair_over_algebraic Seam.with_liouville Seam.with_liouville_over_algebraic Seam.classical_liouville Seam.champernowne_besicovitch_liouville | "$nanoda" <(echo "$config")
