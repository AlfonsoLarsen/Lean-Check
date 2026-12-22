import Mathlib

/-!
# Lambert in the complex plane, stage 1

Lacunary Lambert moments `L_s(α) = ∑ u_k^s α^{u_k} / (1 - α^{u_k})` and their two real
coordinates. This file proves the easy direction of the criterion: if `α ^ u k` is real
for all large `k`, then every imaginary part `Im L_s(α)` is an algebraic number, so the
real and imaginary parts are not algebraically independent over the algebraic numbers.

The converse (sufficiency) is the content of the paper and is not formalized here.
-/

open Complex Filter Topology

namespace LambertC

/-- The `k`-th term of the lacunary Lambert moment of order `s`. -/
noncomputable def term (α : ℂ) (u : ℕ → ℕ) (s k : ℕ) : ℂ :=
  (u k : ℂ) ^ s * (α ^ u k / (1 - α ^ u k))

/-- The lacunary Lambert moment `L_s(α)`. -/
noncomputable def moment (α : ℂ) (u : ℕ → ℕ) (s : ℕ) : ℂ :=
  ∑' k, term α u s k

/-- The two real coordinates of the moments, embedded in `ℂ`:
`(s, false) ↦ Re L_s(α)` and `(s, true) ↦ Im L_s(α)`. -/
noncomputable def coord (α : ℂ) (u : ℕ → ℕ) (i : ℕ × Bool) : ℂ :=
  if i.2 then ((moment α u i.1).im : ℂ) else ((moment α u i.1).re : ℂ)

/-- Complex conjugation preserves algebraicity over `ℚ`. -/
theorem isAlgebraic_conj {z : ℂ} (h : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ ((starRingEnd ℂ) z) :=
  h.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)

/-- The imaginary unit is algebraic over `ℚ`. -/
theorem isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.X_pow_add_C_ne_zero (by norm_num) 1, ?_⟩
  simp [Complex.I_sq]

/-- The imaginary part of an algebraic complex number is algebraic. -/
theorem isAlgebraic_im {z : ℂ} (h : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ ((z.im : ℝ) : ℂ) := by
  have hz : z ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.mpr h
  have hc : (starRingEnd ℂ) z ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.mpr (isAlgebraic_conj h)
  have hI : Complex.I ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.mpr isAlgebraic_I
  have h2 : (2 : ℂ) ∈ algebraicClosure ℚ ℂ := by
    have := natCast_mem (algebraicClosure ℚ ℂ) 2
    simpa using this
  rw [Complex.im_eq_sub_conj]
  exact mem_algebraicClosure_iff.mp (div_mem (sub_mem hz hc) (mul_mem h2 hI))

/-- Every term of the moment is an algebraic number. -/
theorem isAlgebraic_term {α : ℂ} (ha : IsAlgebraic ℚ α) (u : ℕ → ℕ) (s k : ℕ) :
    IsAlgebraic ℚ (term α u s k) := by
  have hα : α ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.mpr ha
  apply mem_algebraicClosure_iff.mp
  unfold term
  exact mul_mem (pow_mem (natCast_mem _ _) _)
    (div_mem (pow_mem hα _) (sub_mem (one_mem _) (pow_mem hα _)))

/-- A term whose power `α ^ u k` is real has zero imaginary part. -/
theorem term_im_eq_zero {α : ℂ} {u : ℕ → ℕ} {s k : ℕ} (h0 : (α ^ u k).im = 0) :
    (term α u s k).im = 0 := by
  set r : ℝ := (α ^ u k).re with hr
  have hx : α ^ u k = (r : ℂ) := Complex.ext (by simp [hr]) (by simp [h0])
  have ht : term α u s k = (((u k : ℝ) ^ s * (r / (1 - r)) : ℝ) : ℂ) := by
    unfold term
    rw [hx]
    push_cast
    ring
  rw [ht, Complex.ofReal_im]

/-- **Easy direction.** If `α ^ u k` is real for all large `k`, then `Im L_s(α)` is
algebraic for every `s`. -/
theorem im_moment_isAlgebraic {α : ℂ} (ha : IsAlgebraic ℚ α) (u : ℕ → ℕ)
    (hreal : ∀ᶠ k in atTop, (α ^ u k).im = 0) (s : ℕ) :
    IsAlgebraic ℚ (((moment α u s).im : ℝ) : ℂ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hreal
  have hterm : ∀ k ∉ Finset.range N, (term α u s k).im = 0 := by
    intro k hk
    have hk' : N ≤ k := by simpa using hk
    exact term_im_eq_zero (hN k hk')
  by_cases hs : Summable (term α u s)
  · have h1 : HasSum (fun k => (term α u s k).im) (moment α u s).im :=
      Complex.hasSum_im hs.hasSum
    have h2 : HasSum (fun k => (term α u s k).im)
        (∑ k ∈ Finset.range N, (term α u s k).im) :=
      hasSum_sum_of_ne_finset_zero hterm
    rw [h1.unique h2]
    push_cast
    apply mem_algebraicClosure_iff.mp
    apply sum_mem
    intro k _
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_im (isAlgebraic_term ha u s k))
  · have h0 : moment α u s = 0 := tsum_eq_zero_of_not_summable hs
    rw [h0]
    simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))

/-- **Necessity in the criterion.** If `α ^ u k` is real for all large `k`, the family of
real and imaginary parts of the moments is not algebraically independent over the
algebraic numbers. -/
theorem not_independent_of_eventually_real {α : ℂ} (ha : IsAlgebraic ℚ α) (u : ℕ → ℕ)
    (hreal : ∀ᶠ k in atTop, (α ^ u k).im = 0) :
    ¬ AlgebraicIndependent (algebraicClosure ℚ ℂ) (coord α u) := by
  intro h
  have hq : IsAlgebraic ℚ (coord α u (0, true)) := by
    simpa [coord] using im_moment_isAlgebraic ha u hreal 0
  exact h.transcendental (0, true) (IsAlgebraic.tower_top (L := algebraicClosure ℚ ℂ) hq)

/-- `(i/2)^(2m)` is real. -/
theorem im_half_I_pow_even (m : ℕ) : ((Complex.I / 2) ^ (2 * m)).im = 0 := by
  have hsq : (Complex.I / 2) ^ 2 = ((-1 / 4 : ℝ) : ℂ) := by
    rw [div_pow, Complex.I_sq]
    push_cast
    ring
  rw [pow_mul, hsq, ← Complex.ofReal_pow, Complex.ofReal_im]

/-- **The control example of the paper.** For `α = i/2` and exponents that are all even,
all imaginary parts vanish from the start, so the family is dependent. -/
theorem half_I_even_not_independent (u : ℕ → ℕ) (heven : ∀ k, Even (u k)) :
    ¬ AlgebraicIndependent (algebraicClosure ℚ ℂ) (coord (Complex.I / 2) u) := by
  have ha : IsAlgebraic ℚ (Complex.I / 2) := by
    apply mem_algebraicClosure_iff.mp
    have h2 : (2 : ℂ) ∈ algebraicClosure ℚ ℂ := by
      have := natCast_mem (algebraicClosure ℚ ℂ) 2
      simpa using this
    exact div_mem (mem_algebraicClosure_iff.mpr isAlgebraic_I) h2
  apply not_independent_of_eventually_real ha u
  refine Eventually.of_forall (fun k => ?_)
  obtain ⟨m, hm⟩ := heven k
  rw [hm, ← two_mul]
  exact im_half_I_pow_even m

end LambertC
