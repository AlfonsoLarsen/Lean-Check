module
public import Jose.Mass

@[expose] public section

/-! Uniform choice of cut in terms of the coefficient height. -/
noncomputable section
namespace Jose

theorem cost {ι σ : Type} (a : ι → ℕ → ℕ) (A : ι × ℕ → σ → ℤ) (b : σ → ℤ)
    (B K N₀ : ℕ) (hB : 2 ≤ B)
    (hs : ∀ (q : ℝ), 0 < q → q < 1 → ∀ j,
      Summable (fun v : ι × ℕ => |(A v j : ℝ)| * q ^ (a v.1 v.2)))
    (F : Finset (σ →₀ ℕ)) :
    ∃ L : ℕ, ∀ H : ℕ, ∃ (n : ℕ) (q : ℝ),
      1 ≤ n ∧ N₀ ≤ 2*n ∧ 0 < q ∧ q < 1 ∧ q^(2*(K+1)) = 1/2 ∧
      1/(2:ℝ)^(L*(H+1)) ≤ 1/(2 * (B:ℝ)^(K*(2*n))) ∧
      ∀ P : MvPolynomial σ ℤ, P.support ⊆ F →
        (∀ t, |(P.coeff t : ℝ)| ≤ (2:ℝ)^H) → ∀ S : Finset (ι × ℕ),
          4 * mass a q (subPoly A b S P) ≤ (2:ℝ)^n := by
  let q := (1/2 : ℝ) ^ ((↑(2*(K+1) : ℕ) : ℝ)⁻¹)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hqe : q^(2*(K+1)) = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  obtain ⟨C, _, hm⟩ := mass_bound a A b q hq (hs q hq hq') F
  obtain ⟨c,hc⟩ := exists_nat_gt (4*C)
  let D := N₀ + c + 1
  have hD : 1 ≤ D := by unfold D; omega
  refine ⟨1 + B * (K * (2*D)), ?_⟩
  intro H
  let n := D * (H+1)
  have hn : D + H ≤ n := by
    unfold n
    rw [mul_add, mul_one, add_comm]
    exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_right H hD) D
  refine ⟨n, q, by omega, by unfold D at hn; omega, hq, hq', hqe, ?_, ?_⟩
  · have hB' : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hpow : (B:ℝ) ≤ 2 ^ B := by exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
    apply one_div_le_one_div_of_le (by positivity)
    calc
      2 * (B:ℝ)^(K*(2*n)) ≤ 2 * ((2:ℝ)^B)^(K*(2*n)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB'.le hpow _) (by norm_num)
      _ = (2:ℝ) ^ (B*(K*(2*n)) + 1) := by rw [pow_succ, pow_mul _ B, mul_comm]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        unfold n
        rw [add_mul 1, one_mul, mul_assoc B, mul_assoc K, mul_assoc 2]
        omega
  · intro P hp hc' S
    have hpow : (4*C) ≤ (2:ℝ)^c :=
      hc.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := c)).le)
    calc
      4 * mass a q (subPoly A b S P) ≤ 4 * (C * (2:ℝ)^H) :=
        mul_le_mul_of_nonneg_left (hm _ (by positivity) P hp hc' S) (by norm_num)
      _ ≤ (2:ℝ) ^ (c + H) := by
        rw [← mul_assoc, pow_add]
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold D at hn; omega)

end Jose
