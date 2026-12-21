module
public import Jose.Analytic

@[expose] public section

/-! # The mean survivor seat for a geometric circle size -/

noncomputable section
namespace Jose

/-- Probability of the first head at toss n under fair independent tosses.
Using zero mass at zero allows sums over all natural numbers. -/
def coinMass (n : ℕ) : ℝ := if n = 0 then 0 else (1 / (2:ℝ))^n

/-- The expected zero-based survivor position. -/
def mean (p : ℕ) : ℝ := ∑' n, (J p n : ℝ) * coinMass n

theorem coin_nonneg (n : ℕ) : 0 ≤ coinMass n := by
  unfold coinMass
  split <;> positivity

theorem coin_hasSum : HasSum coinMass 1 := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (1/2)
  norm_num [coinMass, pow_succ] at h ⊢
  exact h

theorem coin_normalized :
    (∑' n : ℕ, if n = 0 then (0:ℝ) else (1/2)^n) = 1 := coin_hasSum.tsum_eq

theorem coin_summable : Summable coinMass := coin_hasSum.summable

private theorem seatTerm (p n : ℕ) :
    (J p n : ℝ) * coinMass n = (J p n : ℝ) * (1/2)^n := by
  by_cases hn : n = 0 <;> simp [hn, coinMass]

theorem mean_summable (p : ℕ) : Summable (fun n => (J p n : ℝ) * coinMass n) := by
  simp_rw [seatTerm]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(1:ℝ)/2‖ < 1 by norm_num))
  intro n
  rw [pow_one]
  gcongr
  exact J_le p n

theorem mean_eq (p : ℕ) :
    mean p = iteratedDeriv 0 (fun z : ℝ => ∑' n, (J p n : ℝ) * z^n) (1/2) := by
  rw [mean, iteratedDeriv_zero]
  exact tsum_congr (seatTerm p)

/-- Algebraic independence over ℚ of a real family also rules out polynomial
relations with arbitrary complex algebraic coefficients. -/
theorem indep_complex {σ : Type} {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => (x i : ℂ)) :=
  (hx.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective).algebraicClosure

end Jose
