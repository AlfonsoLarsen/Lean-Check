module
public import Mathlib

@[expose] public section

/-! # Clearing rational coefficients and indexing weighted series by labels -/

namespace Jose
open Polynomial

private theorem clear_eval (W : Polynomial ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ n : ℕ, ∃ t : ℤ, (t : ℚ) = (d : ℚ) * W.eval (n : ℚ) := by
  induction W using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d, hd, ht⟩ := hp
    obtain ⟨e, he, hu⟩ := hq
    refine ⟨d * e, mul_ne_zero hd he, fun n => ?_⟩
    obtain ⟨t, ht⟩ := ht n
    obtain ⟨u, hu⟩ := hu n
    refine ⟨e * t + d * u, ?_⟩
    push_cast
    rw [ht, hu, eval_add]
    ring
  | monomial k a =>
    refine ⟨a.den, by exact_mod_cast a.den_nz, fun n => ⟨a.num * (n:ℤ)^k, ?_⟩⟩
    push_cast
    rw [eval_monomial, ← mul_assoc, Rat.den_mul_eq_num]

private theorem clear_one (W : Polynomial ℚ) (c : ℚ) :
    ∃ (b r : ℤ), r ≠ 0 ∧ (b : ℚ) = (r : ℚ) * c ∧
      ∀ n : ℕ, ∃ t : ℤ, (t : ℚ) = (r : ℚ) * W.eval (n : ℚ) := by
  obtain ⟨d, hd, h⟩ := clear_eval W
  refine ⟨d * c.num, d * (c.den : ℤ), mul_ne_zero hd (by exact_mod_cast c.den_nz), ?_, ?_⟩
  · push_cast
    rw [mul_assoc, Rat.den_mul_eq_num]
  · intro n
    obtain ⟨t, ht⟩ := h n
    refine ⟨(c.den : ℤ) * t, ?_⟩
    push_cast
    rw [ht]
    ring

theorem summable_eval_geo (W : Polynomial ℚ) {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    Summable (fun n : ℕ => (↑(W.eval (n : ℚ) : ℚ) : ℝ) * x ^ n) := by
  induction W using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, Rat.cast_add, add_mul] using hp.add hq
  | monomial k a =>
    have h : ‖x‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hx]
    simpa only [eval_monomial, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, mul_assoc]
      using (summable_pow_mul_geometric_of_norm_lt_one k h).mul_left (a : ℝ)

/-- Simultaneous integer representation on the disjoint union of supports.
The scalar for each coordinate clears both its polynomial and its constant. -/
theorem clear_weights {ι σ : Type} [DecidableEq ι]
    (a : ι → ℕ → ℕ) (ha : ∀ i, StrictMono (a i)) (g : σ → ι)
    (W : σ → Polynomial ℚ) (c : σ → ℚ) (x : ℝ) (hx : 0 < x) (h1 : x < 1) :
    ∃ (A : ι × ℕ → σ → ℤ) (b r : σ → ℤ), (∀ j, r j ≠ 0) ∧
      (∀ v j, (A v j : ℚ) = if v.1 = g j then (r j : ℚ) * (W j).eval (a v.1 v.2 : ℚ) else 0) ∧
      (∀ (q : ℝ), 0 < q → q < 1 → ∀ j, Summable (fun v : ι × ℕ =>
        |(A v j : ℝ)| * q ^ (a v.1 v.2))) ∧
      (∀ j, (b j : ℝ) + ∑' v : ι × ℕ, (A v j : ℝ) * x ^ (a v.1 v.2) =
        (r j : ℝ) * ((c j : ℝ) + ∑' k, (↑((W j).eval (a (g j) k : ℚ) : ℚ) : ℝ) * x ^ (a (g j) k))) := by
  choose b r hr hb h using fun j => clear_one (W j) (c j)
  choose t ht using h
  let A : ι × ℕ → σ → ℤ := fun v j => if v.1 = g j then t j (a v.1 v.2) else 0
  have ht' (j : σ) (n : ℕ) :
      (t j n : ℝ) = (r j : ℝ) * (↑((W j).eval (n : ℚ) : ℚ) : ℝ) := by
    simpa using congrArg (fun y : ℚ => (y : ℝ)) (ht j n)
  have series (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (j : σ) :
      HasSum (fun v : ι × ℕ => (A v j : ℝ) * q ^ (a v.1 v.2))
        ((r j : ℝ) * ∑' k, (↑((W j).eval (a (g j) k : ℚ) : ℚ) : ℝ) * q ^ (a (g j) k)) := by
    have hinj : Function.Injective (fun k : ℕ => (g j, k)) :=
      fun _ _ he => congrArg Prod.snd he
    apply (hinj.hasSum_iff ?_).mp
    · have hs := (summable_eval_geo (W j) hq hq1).comp_injective (ha (g j)).injective
      simpa only [Function.comp_def, A, ite_true, ht', mul_assoc] using hs.hasSum.mul_left (r j : ℝ)
    · rintro ⟨i, k⟩ hne
      have hi : i ≠ g j := by rintro rfl; exact hne ⟨k, rfl⟩
      simp [A, hi]
  refine ⟨A, b, r, hr, ?_, ?_, ?_⟩
  · intro v j
    by_cases hv : v.1 = g j <;> simp [A, hv, ht]
  · intro q hq hq1 j
    simpa only [abs_mul, abs_of_nonneg (pow_nonneg hq.le _)] using
      (series q hq hq1 j).summable.abs
  · intro j
    have hb' : (b j : ℝ) = (r j : ℝ) * (c j : ℝ) := by
      simpa using congrArg (fun y : ℚ => (y : ℝ)) (hb j)
    rw [hb', (series x hx h1 j).tsum_eq, mul_add]

end Jose
