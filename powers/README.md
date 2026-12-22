# Decimal concatenations of the integer powers

Formalisation in progress for Alfonso Diego Larsen's [preprint](https://doi.org/10.5281/zenodo.25543169).
Run `bash powers/check.sh` from the repository root. This uses Lean 4.37.1
and the exact Mathlib manifest from Note VII. Build products stay in
`powers/.lake`. The verification of Notes I–X is separate.

* `Series.lean` proves summability of the ordinary unpadded decimal
  series and identifies it with the block limit. As in Note VII, the
  stream indexed by m has exponent m+1.
* `Potential.lean` proves the rational recurrence by induction, with
  a denominator bound and a majorant for every exponent.
* `Colours.lean` proves the signed carry and descending colour argument
  **after** coordinate projection. Row indices here are positive powers.
* `Limits.lean` treats moving boundaries of every residue class, allowing
  empty blocks, and classifies bounded slots using the Note VII ultrafilter.

* `Radical.lean` proves irreducibility by Eisenstein and rational coordinate separation.
* `Isolation.lean` deduces the marked pattern for arbitrary finite sets of
  positive powers from one real equality of grouped radical sums.

* `Seams.lean` connects the rational continuations with the real decimal,
  bounding the error even when the boundary positions repeat.

A passing run checks the listed modules. The algebraic independence and
height bound of Theorem 1 are still under development.
