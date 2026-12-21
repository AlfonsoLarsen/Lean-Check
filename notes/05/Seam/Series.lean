module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Ring

/-! Taylor coefficients and geometric bounds for rational functions on powers. -/

@[expose] public section

open Filter Topology Polynomial

namespace Seam
noncomputable section

variable {E : Subfield ℂ} {P Q : Polynomial E} {α : E} {u : ℕ → ℕ}

/-- Numerator left after extracting the first `d` terms and dividing by `X^d`. -/
def seriesRemainder (P Q : Polynomial E) : ℕ → Polynomial E
  | 0 => P
  | d+1 =>
    let R := seriesRemainder P Q d
    (R - C (R.eval 0) * Q).divX

def seriesCoeff (P Q : Polynomial E) (d : ℕ) : E :=
  (seriesRemainder P Q d).eval 0

theorem seriesCoeff_zero (hP0 : P.eval 0 = 0) (Q : Polynomial E) :
    seriesCoeff P Q 0 = 0 := hP0

theorem seriesCoeff_nonzero (hPne : P ≠ 0) (Q : Polynomial E) :
    ∃ i, seriesCoeff P Q i ≠ 0 := by
  by_contra! h
  have he (d j : ℕ) : (seriesRemainder P Q d).coeff j = P.coeff (j + d) := by
    induction d generalizing j with
    | zero => rfl
    | succ d ih =>
      have h' : (seriesRemainder P Q d).eval 0 = 0 := h d
      rw [seriesRemainder]
      simp only [h', map_zero, zero_mul, sub_zero, coeff_divX, ih]
      congr 1
      omega
  apply hPne
  ext n : 2
  rw [coeff_zero, ← Nat.zero_add n, ← he n 0, coeff_zero_eq_eval_zero]
  exact h n

theorem seriesRemainder_step (hQ0 : Q.eval 0 = 1) (P : Polynomial E) (d : ℕ) (x : E) :
    (seriesRemainder P Q d).eval x =
      seriesCoeff P Q d * Q.eval x + x * (seriesRemainder P Q (d + 1)).eval x := by
  let R := seriesRemainder P Q d
  have hz : (R - C (R.eval 0) * Q).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_C, hQ0, mul_one, sub_self]
  have p := Polynomial.X_mul_divX_add (R - C (R.eval 0) * Q)
  rw [hz, map_zero, add_zero] at p
  have q := congrArg (Polynomial.eval x) p
  rw [eval_mul, eval_X, eval_sub, eval_mul, eval_C] at q
  exact (eq_add_of_sub_eq' q.symm)

theorem seriesRemainder_eval (hQ0 : Q.eval 0 = 1) (P : Polynomial E) (d : ℕ) (x : E)
    (hx : Q.eval x ≠ 0) :
    P.eval x / Q.eval x - ∑ i ∈ Finset.range d, seriesCoeff P Q i * x ^ i =
      ((seriesRemainder P Q d).eval x / Q.eval x) * x ^ d := by
  induction d with
  | zero => simp [seriesRemainder]
  | succ d ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, seriesRemainder_step hQ0 P d x,
      add_div, mul_div_cancel_right₀ _ hx, pow_succ]
    ring

/-- The quotient of any fixed numerator by Q is bounded on all these powers.
At any isolated poles, Lean's division by zero is interpreted as zero. -/
theorem series_quotient_bounded (R : Polynomial E) (hQ0 : Q.eval 0 = 1)
    (ha1 : ‖(α : ℂ)‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖R.eval (α ^ n) / Q.eval (α ^ n)‖ ≤ C := by
  have ht : Tendsto (fun n : ℕ => α ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := α) ha1
  have hq := Q.continuous.continuousAt.tendsto.comp ht
  have hr := R.continuous.continuousAt.tendsto.comp ht
  have hs := (hr.div hq (by simpa using hQ0.trans_ne one_ne_zero)).norm
  obtain ⟨C, hC⟩ := hs.bddAbove_range
  have h (n : ℕ) : ‖R.eval (α ^ n) / Q.eval (α ^ n)‖ ≤ C :=
    hC (Set.mem_range_self n)
  exact ⟨C, (norm_nonneg _).trans (h 0), h⟩

theorem series_no_poles (hQ0 : Q.eval 0 = 1) (ha1 : ‖(α : ℂ)‖ < 1) :
    ∀ᶠ n : ℕ in atTop, Q.eval (α ^ n) ≠ 0 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := α) ha1
  exact (Q.continuous.continuousAt.tendsto.comp ht).eventually_ne (hQ0.trans_ne one_ne_zero)

theorem seriesCoeff_bound (P : Polynomial E) (hQ0 : Q.eval 0 = 1) (ha1 : ‖(α : ℂ)‖ < 1)
    (d : ℕ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖((P.eval (α ^ n) / Q.eval (α ^ n) -
        ∑ i ∈ Finset.range d, seriesCoeff P Q i * α ^ (i * n) : E) : ℂ)‖ ≤
          C * ‖(α : ℂ)‖ ^ (d * n) := by
  obtain ⟨C, _, hC⟩ := series_quotient_bounded (seriesRemainder P Q d) hQ0 ha1
  refine ⟨C, ?_⟩
  filter_upwards [series_no_poles hQ0 ha1] with n hn
  have hpow (i : ℕ) : α ^ (i * n) = (α ^ n) ^ i := by
    rw [Nat.mul_comm, pow_mul]
  change ‖P.eval (α ^ n) / Q.eval (α ^ n) -
    ∑ i ∈ Finset.range d, seriesCoeff P Q i * α ^ (i * n)‖ ≤ C * ‖α‖ ^ (d * n)
  simp only [hpow, seriesRemainder_eval hQ0 P d _ hn]
  rw [norm_mul, ← hpow, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg _) _)

theorem taylor_bounds (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 1) (hPne : P ≠ 0)
    (_ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1) :
    ∃ c : ℕ → E, c 0 = 0 ∧ (∃ i, c i ≠ 0) ∧ ∀ d : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖((P.eval (α ^ n) / Q.eval (α ^ n) -
        ∑ i ∈ Finset.range d, c i * α ^ (i * n) : E) : ℂ)‖ ≤ C * ‖(α : ℂ)‖ ^ (d * n) :=
  ⟨seriesCoeff P Q, seriesCoeff_zero hP0 Q, seriesCoeff_nonzero hPne Q,
    seriesCoeff_bound P hQ0 ha1⟩

/-- A global geometric majorant, without having to cut off an exceptional prefix. -/
theorem series_term_bound (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 1)
    (ha1 : ‖(α : ℂ)‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖((P.eval (α ^ n) / Q.eval (α ^ n) : E) : ℂ)‖ ≤
      C * ‖(α : ℂ)‖ ^ n := by
  obtain ⟨C, hc, hC⟩ := series_quotient_bounded P.divX hQ0 ha1
  refine ⟨C, hc, fun n => ?_⟩
  have he : P = P.divX * X := by
    simpa only [coeff_zero_eq_eval_zero, hP0, map_zero, add_zero] using
      (divX_mul_X_add P).symm
  change ‖P.eval (α ^ n) / Q.eval (α ^ n)‖ ≤ C * ‖α‖ ^ n
  rw [he, eval_mul, eval_X, mul_div_right_comm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg _) _)

theorem series_summable (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 1)
    (_ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1) (hu : StrictMono u) :
    Summable (fun i => ((P.eval (α ^ u i) / Q.eval (α ^ u i) : E) : ℂ)) := by
  obtain ⟨C, _, hC⟩ := series_term_bound hP0 hQ0 ha1
  exact Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (norm_nonneg _) ha1).comp_injective hu.injective).mul_left C)
    (fun i => hC (u i))

theorem geometric_tail_bound {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (hu : StrictMono u) (f : ℕ → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i, ‖f i‖ ≤ C * t ^ u i) :
    ∃ C' : ℝ, ∀ k, ‖(∑' i, f i) - ∑ i ∈ Finset.range k, f i‖ ≤ C' * t ^ u k := by
  have hg := summable_geometric_of_lt_one ht ht1
  have hs : Summable f :=
    Summable.of_norm_bounded ((hg.comp_injective hu.injective).mul_left C) hf
  refine ⟨C * (1 - t)⁻¹, fun k => ?_⟩
  have shift (i : ℕ) : u k + i ≤ u (i + k) := by
    induction i with
    | zero => simp
    | succ i ih => exact lt_of_le_of_lt ih (hu (show i + k < i.succ + k by omega))
  have hcomp (i : ℕ) : ‖f (i + k)‖ ≤ C * t ^ u k * t ^ i := by
    rw [mul_assoc, ← pow_add]
    exact (hf (i + k)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht1.le (shift i)) hc)
  have hsum : Summable (fun i => ‖f (i+k)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hcomp (hg.mul_left (C * t ^ u k))
  rw [← hs.sum_add_tsum_nat_add k, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  have hle := hsum.tsum_le_tsum hcomp (hg.mul_left (C * t ^ u k))
  rw [tsum_mul_left, tsum_geometric_of_lt_one ht ht1, mul_right_comm] at hle
  exact hle

theorem tail_bound (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 1)
    (_ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1) (hu : StrictMono u) :
    ∃ C : ℝ, ∀ k,
      ‖(∑' i, ((P.eval (α ^ u i) / Q.eval (α ^ u i) : E) : ℂ)) -
        ∑ i ∈ Finset.range k, ((P.eval (α ^ u i) / Q.eval (α ^ u i) : E) : ℂ)‖ ≤
          C * ‖(α : ℂ)‖ ^ u k := by
  obtain ⟨C, hc, hC⟩ := series_term_bound hP0 hQ0 ha1
  exact geometric_tail_bound (norm_nonneg _) ha1 hu _ hc (fun i => hC (u i))

/-! ## Uniform estimates for the two quadratic denominators of Binet's formulas -/

def signDenom (σ : E) : Polynomial E := 1 - C σ * X ^ 2

theorem signDenom_eval (σ x : E) :
    (signDenom σ).eval x = 1 - σ * x ^ 2 := by
  rw [signDenom, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]

theorem signDenom_zero (σ : E) :
    (signDenom σ).eval 0 = 1 := by
  simp [signDenom_eval]

def signCoeff (σ : E) (d : ℕ) : E := seriesCoeff X (signDenom σ) d

theorem signCoeff_zero (σ : E) : signCoeff σ 0 = 0 :=
  seriesCoeff_zero eval_X _

theorem signCoeff_one (σ : E) : signCoeff σ 1 = 1 := by
  have hx : (X : Polynomial E).divX = 1 := by
    simpa using (divX_X_pow (R := E) (n := 1))
  simp [signCoeff, seriesCoeff, seriesRemainder, hx]

theorem signCoeff_finite (s : ℕ → E) (hs : ∀ k, s k = 1 ∨ s k = -1) (i : ℕ) :
    (Set.range (fun k => signCoeff (s k) i)).Finite := by
  apply ((Set.finite_singleton (signCoeff (-1 : E) i)).insert
    (signCoeff (1 : E) i)).subset
  rintro x ⟨k,rfl⟩
  rcases hs k with h|h <;> simp [h]

theorem signCoeff_bound (ha1 : ‖(α : ℂ)‖ < 1) (σ : E) (d : ℕ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖((α ^ n / (1 - σ * (α ^ n)^2) -
        ∑ i ∈ Finset.range d, signCoeff σ i * α ^ (i * n) : E) : ℂ)‖ ≤
          C * ‖(α : ℂ)‖ ^ (d * n) := by
  simpa only [eval_X, signDenom_eval, signCoeff] using
    seriesCoeff_bound X (signDenom_zero σ) ha1 d

theorem sign_taylor (_ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1) (s : ℕ → E)
    (hs : ∀ k, s k = 1 ∨ s k = -1) :
    ∃ c : ℕ → ℕ → E, (∀ k, c k 0 = 0) ∧ (∀ k, c k 1 = 1) ∧
      (∀ i, (Set.range (fun k => c k i)).Finite) ∧ ∀ d : ℕ, ∃ C : ℝ,
        ∀ᶠ n : ℕ in atTop, ∀ k,
        ‖((α ^ n / (1 - s k * (α ^ n)^2) -
          ∑ i ∈ Finset.range d, c k i * α ^ (i * n) : E) : ℂ)‖ ≤
            C * ‖(α : ℂ)‖ ^ (d * n) := by
  refine ⟨fun k => signCoeff (s k), fun k => signCoeff_zero _, fun k => signCoeff_one _,
    signCoeff_finite s hs, fun d => ?_⟩
  obtain ⟨U, hU⟩ := signCoeff_bound ha1 1 d
  obtain ⟨V, hV⟩ := signCoeff_bound ha1 (-1) d
  refine ⟨max U V, ?_⟩
  filter_upwards [hU, hV] with n hn hp
  intro k
  rcases hs k with h|h
  · rw [h]
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
  · rw [h]
    exact hp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg _) _))

theorem sign_term_bound (ha1 : ‖(α : ℂ)‖ < 1) (s : ℕ → E)
    (hs : ∀ k, s k = 1 ∨ s k = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, ‖((α ^ n / (1 - s k * (α ^ n)^2) : E) : ℂ)‖ ≤
      C * ‖(α : ℂ)‖ ^ n := by
  have bound (σ : E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖((α ^ n / (1 - σ * (α ^ n)^2) : E) : ℂ)‖ ≤ C * ‖(α : ℂ)‖ ^ n := by
    simpa only [eval_X, signDenom_eval] using
      series_term_bound eval_X (signDenom_zero σ) ha1
  obtain ⟨U, hu, hU⟩ := bound 1
  obtain ⟨V, _, hV⟩ := bound (-1)
  refine ⟨max U V, hu.trans (le_max_left _ _), fun n k => ?_⟩
  rcases hs k with h|h
  · rw [h]
    exact (hU n).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
  · rw [h]
    exact (hV n).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg _) _))

theorem sign_summable (_ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1) (hu : StrictMono u)
    (s : ℕ → E) (hs : ∀ k, s k = 1 ∨ s k = -1) :
    Summable (fun i => ((α ^ u i / (1 - s i * (α ^ u i)^2) : E) : ℂ)) := by
  obtain ⟨C, _, hC⟩ := sign_term_bound ha1 s hs
  exact Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (norm_nonneg _) ha1).comp_injective hu.injective).mul_left C)
    (fun i => hC (u i) i)

theorem sign_tail (_ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1) (hu : StrictMono u)
    (s : ℕ → E) (hs : ∀ k, s k = 1 ∨ s k = -1) :
    ∃ C : ℝ, ∀ k,
      ‖(∑' i, ((α ^ u i / (1 - s i * (α ^ u i)^2) : E) : ℂ)) -
        ∑ i ∈ Finset.range k, ((α ^ u i / (1 - s i * (α ^ u i)^2) : E) : ℂ)‖ ≤
          C * ‖(α : ℂ)‖ ^ u k := by
  obtain ⟨C, hc, hC⟩ := sign_term_bound ha1 s hs
  exact geometric_tail_bound (norm_nonneg _) ha1 hu _ hc (fun i => hC (u i) i)

end
end Seam
