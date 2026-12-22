# Algebraic independence of the digit-concatenation constants of the integer powers

Lean 4 formalisation of Theorem 1 in [Alfonso Diego Larsen's preprint](https://doi.org/10.5281/zenodo.25543169).
The entry point is [Theorem.lean](Theorem.lean). Both statements are in the namespace `PowerSeam`.

| Result | Statement in Lean |
| --- | --- |
| Algebraic independence of the countably infinite family over the rationals | `integer_powers_independent : AlgebraicIndependent ℚ Seam.concat` |
| Quantitative lower bound at every nonnegative real height | `integer_powers_measure`, for `P : MvPolynomial (↥S) ℤ` |

[Digits.lean](../notes/07/Digits.lean) defines `Seam.concat m` by summing the ordinary unpadded decimal words of the powers with exponent `m + 1`. Thus indices 0 and 1 denote the Champernowne and Besicovitch decimals. [Series.lean](Series.lean) proves that this series converges for every index. In the finite-set formulation, the elements of `S` are the actual positive powers and `digits n = Seam.concat (n - 1)`.

For each fixed finite set of powers and degree bound, Lean proves the existence of a single natural number $K$ that works for every real $H \ge 0$ and every nonzero integer polynomial of that degree or lower whose coefficients have absolute value at most $10^H$. The conclusion is

$$
\left|P((C_m)_{m\in S})\right| \geq 10^{-K(H+1)}.
$$

The formal proof obtains the separation constant by compactness along a free ultrafilter. It proves the stated existence of $K(S,d)$ without evaluating the explicit formula for $K$ given in Section 10 of the preprint.

## Reproduce the checks

With Elan installed, run from the repository root on branch `integer-powers`.

```sh
bash powers/check.sh
```

The script uses the Lean toolchain and Mathlib manifest pinned by Note VII. It stages nine unchanged Note VII modules and the new sources under `powers/.lake/powers`, fetches the Mathlib cache and builds each new module. It checks the build log for warnings and unfinished proofs and runs `leanchecker` on each new module. The final two `#print axioms` commands in [Theorem.lean](Theorem.lean) report the dependencies of the two results.

## Guide to the proof

| Step | Files | What is proved |
| --- | --- | --- |
| Digit series and rational approximations | [Series](Series.lean), [Potential](Potential.lean), [Seams](Seams.lean) | The rational continuation bounds the error even when adjacent widths share the same position. |
| Marked powers | [Colours](Colours.lean), [Radical](Radical.lean), [Isolation](Isolation.lean) | Rational projection onto radical coordinates and descending induction force the marked digit pattern. |
| Separation | [Limits](Limits.lean), [Setup](Setup.lean), [Collect](Collect.lean), [Window](Window.lean) | Classifying the limiting residues of all slots gives a uniform gap outside the exact marked words. |
| Finite sums | [Expansion](Expansion.lean), [Den](Den.lean), [Budget](Budget.lean), [Lower](Lower.lean) | Counting words by their indices bounds the full tail, including collisions. Every central term has the required sign and at least one occurs. |
| Transfer to the real decimals | [Bounds](Bounds.lean), [Leading](Leading.lean) | A uniform substitution estimate and the scale choice preserve the lower bound for a fixed leading monomial. |
| Uniformity and algebraic independence | [Normal](Normal.lean), [RealMeasure](RealMeasure.lean), [Independence](Independence.lean), [Theorem](Theorem.lean) | Maximising over finite supports, rounding real heights and clearing rational coefficients give both conclusions. |
