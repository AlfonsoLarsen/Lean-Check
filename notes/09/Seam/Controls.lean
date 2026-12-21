module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Controls for the rational-function theorem. The main result is passed
as an argument so the reductions can be checked separately. -/

@[expose] public section

open Filter Topology Polynomial

namespace Seam

/-- The rational-function statement over the complex numbers. -/
def Statement : Prop :=
  ∀ (P Q : Polynomial ℂ)
    (_ : ∀ n, IsAlgebraic ℚ (P.coeff n))
    (_ : ∀ n, IsAlgebraic ℚ (Q.coeff n))
    (_ : P.eval 0 = 0) (_ : Q.eval 0 = 1) (_ : P ≠ 0)
    (α : ℂ) (_ : IsAlgebraic ℚ α) (_ : α ≠ 0) (_ : ‖α‖ < 1)
    (u : ℕ → ℕ) (_ : StrictMono u) (_ : ∀ i, 0 < u i)
    (r : ℚ) (_ : 1 < r) (_ : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (_ : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (_ : ∀ k, Q.eval (α ^ u k) ≠ 0),
    Transcendental ℚ (∑' k, P.eval (α ^ u k) / Q.eval (α ^ u k))

/-- Variant needed when the nonleading sign varies with the index. -/
def SignStatement : Prop :=
  ∀ (α : ℂ) (_ : IsAlgebraic ℚ α) (_ : α ≠ 0) (_ : ‖α‖ < 1)
    (u : ℕ → ℕ) (_ : StrictMono u) (_ : ∀ i, 0 < u i)
    (r : ℚ) (_ : 1 < r) (_ : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (_ : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (s : ℕ → ℂ) (_ : ∀ k, s k = 1 ∨ s k = -1),
    Transcendental ℚ (∑' k, α ^ u k / (1 - s k * (α ^ u k)^2))

theorem controls_real {x : ℝ} (h : Transcendental ℚ (x : ℂ)) :
    Transcendental ℚ x := by
  intro hx
  exact h (IsAlgebraic.algebraMap (A := ℂ) hx)

theorem controls_denominator {x : ℝ} (hx : 0 < x) (h1 : x < 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {m : ℕ} (hm : 0 < m) :
    0 < 1 - s * x ^ m := by
  rcases hs with rfl|rfl
  · simpa using sub_pos.mpr (pow_lt_one₀ hx.le h1 hm.ne')
  · have hx' := pow_pos hx m
    linarith

/-- The real specialization x/(1-s·x^m) for s in {1,-1}. -/
theorem controls_kernel (main : Statement)
    (x : ℝ) (hx : IsAlgebraic ℚ x) (hx0 : 0 < x) (hx1 : x < 1)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (m : ℕ) (hm : 0 < m)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, x ^ u k / (1 - s * (x ^ u k)^m)) := by
  let Q : Polynomial ℂ := 1 - C (s : ℂ) * X ^ m
  have hX : ∀ n, IsAlgebraic ℚ ((X : Polynomial ℂ).coeff n) := by
    intro n
    rw [coeff_X]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  have hsalg : IsAlgebraic ℚ (s : ℂ) := by
    rcases hs with rfl|rfl
    · rw [Complex.ofReal_one]
      exact isAlgebraic_one
    · rw [Complex.ofReal_neg, Complex.ofReal_one]
      exact isAlgebraic_one.neg
  have hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n) := by
    intro n
    unfold Q
    rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one]
    apply IsAlgebraic.sub
    · split
      · exact isAlgebraic_one
      · exact isAlgebraic_zero
    · apply hsalg.mul
      split
      · exact isAlgebraic_one
      · exact isAlgebraic_zero
  have hden : ∀ k, Q.eval ((x : ℂ)^u k) ≠ 0 := by
    intro k
    have hpos := controls_denominator (pow_pos hx0 (u k))
      (pow_lt_one₀ hx0.le hx1 (hu k).ne') hs hm
    simpa [Q] using (Complex.ofReal_ne_zero.mpr hpos.ne')
  have h := main X Q hX hQ (by simp) (by simp [Q, hm.ne']) X_ne_zero (x : ℂ)
    (IsAlgebraic.algebraMap (A := ℂ) hx) (Complex.ofReal_ne_zero.mpr hx0.ne')
    (by rwa [Complex.norm_of_nonneg hx0.le]) u hmono hu r hr hn hlim hden
  apply controls_real
  rw [Complex.ofReal_tsum]
  simpa [Q] using h

/-- The two Lambert controls, stated simultaneously for arbitrary
real algebraic bases greater than one. -/
theorem controls_lambert (main : Statement)
    (B : ℝ) (hB : 1 < B) (hBalg : IsAlgebraic ℚ B)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (B ^ u k - s)) := by
  have hb := zero_lt_one.trans hB
  have h := controls_kernel main B⁻¹ hBalg.inv (inv_pos.mpr hb)
    (inv_lt_one_of_one_lt₀ hB) s hs 1 (by decide) u hmono hu r hr hn hlim
  have he (k : ℕ) : B⁻¹ ^ u k / (1 - s * (B⁻¹ ^ u k)^1) = 1 / (B ^ u k - s) := by
    rw [pow_one, inv_pow, ← div_eq_mul_inv, one_sub_div (pow_ne_zero _ hb.ne')]
    rw [div_div_eq_mul_div, inv_mul_cancel₀ (pow_ne_zero _ hb.ne')]
  simp_rw [he] at h
  exact h

theorem controls_lambert_minus (main : Statement)
    (B : ℕ) (hB : 2 ≤ B) (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((B : ℝ) ^ u k - 1)) :=
  controls_lambert main B (by exact_mod_cast (show 1 < B from hB)) (isAlgebraic_natCast B)
    1 (Or.inl rfl) u hmono hu r hr hn hlim

theorem controls_lambert_plus (main : Statement)
    (B : ℕ) (hB : 2 ≤ B) (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((B : ℝ) ^ u k + 1)) := by
  simpa only [sub_neg_eq_add] using
    controls_lambert main B (by exact_mod_cast (show 1 < B from hB)) (isAlgebraic_natCast B)
      (-1) (Or.inr rfl) u hmono hu r hr hn hlim

end Seam
