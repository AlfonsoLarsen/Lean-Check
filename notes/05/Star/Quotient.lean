module
public import Seam.Main

/-! Quotients of two convergent sums of fixed rational functions
in a single base, without an independent assumption on the denominator. -/

@[expose] public section
open Polynomial Seam Filter Topology
namespace Star

private lemma coeff_alg_mul {P Q : Polynomial ℂ}
    (hp : ∀ n, IsAlgebraic ℚ (P.coeff n)) (hq : ∀ n, IsAlgebraic ℚ (Q.coeff n))
    (n : ℕ) : IsAlgebraic ℚ ((P*Q).coeff n) := by
  rw [coeff_mul]
  generalize Finset.antidiagonal n = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isAlgebraic_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hp _).mul (hq _)).add ih

/-- A quotient of two fixed rational-function sums is transcendental
unless the rational functions are proportional over the algebraic numbers. -/
theorem quotient_rational_sums
    (P Q T W : Polynomial ℂ)
    (hP : ∀ n, IsAlgebraic ℚ (P.coeff n)) (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n))
    (hT : ∀ n, IsAlgebraic ℚ (T.coeff n)) (hW : ∀ n, IsAlgebraic ℚ (W.coeff n))
    (hp0 : P.eval 0 = 0) (hq0 : Q.eval 0 = 1) (ht0 : T.eval 0 = 0) (hw0 : W.eval 0 = 1)
    (ht : T ≠ 0) (hind : ∀ c : ℂ, IsAlgebraic ℚ c → P*W ≠ Q*(C c*T))
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r:ℝ)))
    (hq : ∀ k, Q.eval (α ^ u k) ≠ 0) (hw : ∀ k, W.eval (α ^ u k) ≠ 0) :
    Transcendental ℚ ((∑' k, P.eval (α^u k) / Q.eval (α^u k)) /
      (∑' k, T.eval (α^u k) / W.eval (α^u k))) := by
  let f := fun k => P.eval (α^u k) / Q.eval (α^u k)
  let g := fun k => T.eval (α^u k) / W.eval (α^u k)
  have hf : Summable f := seam_summable P Q hP hQ hp0 hq0 α ha ha0 ha1 u hu
  have hg : Summable g := seam_summable T W hT hW ht0 hw0 α ha ha0 ha1 u hu
  have hg0 : ∑' k, g k ≠ 0 :=
    (seam_rational_function T W hT hW ht0 hw0 ht α ha ha0 ha1 u hu hp r hr hn hl hw).ne_zero
  let c := (∑' k, f k) / (∑' k, g k)
  intro h
  have hc : IsAlgebraic ℚ c := h
  have haT (n) : IsAlgebraic ℚ ((C c * T).coeff n) := by
    rw [coeff_C_mul]
    exact hc.mul (hT n)
  have hnum (n) : IsAlgebraic ℚ ((P*W-Q*(C c*T)).coeff n) := by
    rw [coeff_sub]
    exact (coeff_alg_mul hP hW _).sub (coeff_alg_mul hQ haT _)
  have herr := seam_rational_function _ _ hnum (coeff_alg_mul hQ hW)
    (by simp [hp0,ht0]) (by simp [hq0,hw0]) (sub_ne_zero.mpr (hind c hc))
    α ha ha0 ha1 u hu hp r hr hn hl (fun k => by rw [eval_mul]; exact mul_ne_zero (hq k) (hw k))
  apply herr.ne_zero
  have he (k) : (P*W-Q*(C c*T)).eval (α^u k)/(Q*W).eval (α^u k) = f k - c*g k := by
    unfold f g
    simp only [eval_sub, eval_mul, eval_C, ← mul_div_assoc, div_sub_div _ _ (hq k) (hw k)]
  simp_rw [he]
  rw [hf.tsum_sub (hg.mul_left c), tsum_mul_left]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hg0).symm

/-- A concrete quotient where both constituent sums are transcendental. -/
theorem quotient_moments
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r:ℝ))) :
    Transcendental ℚ ((∑' k, α ^ u k) / (∑' k, (α ^ u k)^2)) := by
  have hX (m n : ℕ) : IsAlgebraic ℚ (((X : Polynomial ℂ)^m).coeff n) := by
    rw [coeff_X_pow]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  have hi (c : ℂ) (_ : IsAlgebraic ℚ c) :
      (X : Polynomial ℂ)^1*X^0 ≠ X^0*(C c*X^2) := by
    intro e
    have h := congrArg (fun q : Polynomial ℂ => q.coeff 1) e
    norm_num [coeff_C_mul, coeff_X_pow] at h
  simpa using quotient_rational_sums _ _ _ _ (hX 1) (hX 0) (hX 2) (hX 0)
    (by simp) (by simp) (by simp) (by simp) (by simp) hi
    α ha ha0 ha1 u hu hp r hr hn hl (by simp) (by simp)

end Star
