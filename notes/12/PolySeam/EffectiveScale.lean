module

public import PolySeam.Scale

@[expose] public section

/-! # Explicit conversion from consecutive cuts to a height exponent

Use the first scale at which the integer margin covers the height. The
preceding margin may be zero, so we retain a single extra digit when
bounding its scale. This only costs one additional factor of the radix.
-/

namespace PolySeam

/-- The first branch covers a cut starting immediately at the threshold.
The second branch uses minimality of a later cut. -/
def scaleK (b L J M N : ℕ) : ℕ :=
  max (b * (M * ((max N 1 + J) * b ^ (max N 1 + J))))
    ((b + 1) * (M * L * ((J + 1) * b ^ J)))

theorem scaleK_mono {b L J M N b' L' J' M' N' : ℕ}
    (hb : 1 ≤ b) (hbb : b ≤ b') (hL : L ≤ L') (hJ : J ≤ J') (hM : M ≤ M') (hN : N ≤ N') :
    scaleK b L J M N ≤ scaleK b' L' J' M' N' := by
  have hb' := hb.trans hbb
  unfold scaleK
  gcongr

private theorem next_cost {b t J i : ℕ} (hb : 1 < b) (ht : 1 ≤ t) (hi : i < J) :
    (t + 1 + i) * b ^ (t + 1 + i) ≤ (t * b ^ t) * ((J + 1) * b ^ J) := by
  have h₁ : t + 1 + i ≤ t * (J + 1) := by
    have := Nat.le_mul_of_pos_left J ht
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h₂ := Nat.pow_le_pow_right (Nat.zero_lt_one.trans hb) (show t + 1 + i ≤ t + J by omega)
  rw [pow_add b t J] at h₂
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)

/-- For each admissible real height, a whole block of consecutive cuts
satisfies both inequalities with the computable exponent `scaleK`. -/
theorem effective_scale {b L : ℕ} (hb : 1 < b) (hL : 1 ≤ L) (J M N : ℕ)
    (H : ℝ) (hH : 2 ≤ H) :
    ∃ n : ℕ, N ≤ n ∧ ∀ i : Fin J,
      H ≤ (b : ℝ) ^ (((n + i.val) * b ^ (n + i.val)) / L) ∧
      (b : ℝ) ^ (M * ((n + i.val) * b ^ (n + i.val))) ≤ H ^ scaleK b L J M N := by
  classical
  have hb₀ : 0 < b := Nat.zero_lt_one.trans hb
  have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast hb.le
  have hH₁ := one_le_two.trans hH
  have hbH : (b : ℝ) ≤ H ^ b :=
    (show (b : ℝ) ≤ (2 : ℝ) ^ b by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le).trans
      (pow_le_pow_left₀ zero_le_two hH _)
  let n₀ := max N 1
  have hN : N ≤ n₀ := le_max_left _ _
  have h₀ : 1 ≤ n₀ := le_max_right _ _
  have hex : ∃ n : ℕ, n₀ ≤ n ∧ H ≤ (b : ℝ) ^ (n * b ^ n / L) := by
    obtain ⟨k,hk⟩ := exists_nat_ge H
    let t := n₀ + k * L
    have ht : k ≤ t * b ^ t / L := (Nat.le_div_iff_mul_le hL).mpr
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right t (pow_pos hb₀ _)))
    have hk' : (k : ℝ) ≤ (b : ℝ) ^ k := by exact_mod_cast (Nat.lt_pow_self (n := k) hb).le
    exact ⟨t, Nat.le_add_right _ _, hk.trans (hk'.trans (pow_le_pow_right₀ hb₁ ht))⟩
  let n := Nat.find hex
  have hn : n₀ ≤ n ∧ H ≤ (b : ℝ) ^ (n * b ^ n / L) := Nat.find_spec hex
  refine ⟨n, hN.trans hn.1, ?_⟩
  intro i
  have hi := Nat.le_add_right n i.val
  refine ⟨hn.2.trans (pow_le_pow_right₀ hb₁
    (Nat.div_le_div_right (Nat.mul_le_mul hi (Nat.pow_le_pow_right hb₀ hi)))), ?_⟩
  unfold scaleK
  by_cases heq : n = n₀
  · have hit : n + i.val ≤ n₀ + J := by omega
    have hcost := Nat.mul_le_mul_left M
      (Nat.mul_le_mul hit (Nat.pow_le_pow_right hb₀ hit))
    refine (pow_le_pow_right₀ hb₁ hcost).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ hH₁ (le_max_left _ _))
    rw [pow_mul H b]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbH _
  let t := n - 1
  have ht : n₀ ≤ t := by unfold t; omega
  have htn : t < n := by unfold t; omega
  let g := t * b ^ t / L
  have hprev : (b : ℝ) ^ g ≤ H :=
    le_of_not_ge fun hge => Nat.find_min hex htn ⟨ht, hge⟩
  have hprev' : (b : ℝ) ^ (g + 1) ≤ H ^ (b + 1) := by
    rw [pow_succ, pow_succ, mul_comm (H ^ b)]
    exact mul_le_mul hprev hbH (Nat.cast_nonneg _) (zero_le_two.trans hH)
  have hstep := next_cost hb (h₀.trans ht) i.isLt
  rw [show t + 1 = n by unfold t; omega] at hstep
  have hbound : M * ((n + i.val) * b ^ (n + i.val)) ≤
      (g + 1) * (M * L * ((J + 1) * b ^ J)) := by
    calc
      _ ≤ M * ((t * b ^ t) * ((J + 1) * b ^ J)) := Nat.mul_le_mul_left _ hstep
      _ ≤ M * ((L * (g + 1)) * ((J + 1) * b ^ J)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ _ hL).le)
      _ = _ := by ring
  refine (pow_le_pow_right₀ hb₁ hbound).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ hH₁ (le_max_right _ _))
  rw [pow_mul, pow_mul H (b + 1)]
  exact pow_le_pow_left₀ (by positivity) hprev' _

end PolySeam
