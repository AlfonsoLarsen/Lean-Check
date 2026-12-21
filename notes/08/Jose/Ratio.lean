module
public import Mathlib

@[expose] public section

/-! # Pairwise multiplicative independence of the Josephus ratios -/

namespace Jose

private theorem ratios_ordered {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (k l : ℕ) (hl : 0 < l) :
    ((p:ℝ) / ((p:ℝ) - 1)) ^ k ≠ ((q:ℝ) / ((q:ℝ) - 1)) ^ l := by
  intro he
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpq' : (p:ℝ) < q := by exact_mod_cast hpq
  have ha : 0 < (p:ℝ)-1 := by linarith
  have hb : 0 < (q:ℝ)-1 := by linarith
  -- The larger numerator gives the smaller ratio.
  have hlt : (q:ℝ) / ((q:ℝ)-1) < (p:ℝ) / ((p:ℝ)-1) := by
    rw [div_lt_div_iff₀ hb ha]
    linarith
  have hkl : k < l := by
    by_contra! h
    have h1 : 1 ≤ (p:ℝ) / ((p:ℝ)-1) := (one_le_div ha).mpr (by linarith)
    have h2 := pow_lt_pow_left₀ hlt (div_nonneg (Nat.cast_nonneg q) hb.le) hl.ne'
    exact (ne_of_gt (lt_of_lt_of_le h2 (pow_le_pow_right₀ h1 h))) he
  -- Reduced fractions force q^l to divide p^k, contrary to k < l.
  rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne')] at he
  have hprod : p^k * (q-1)^l = q^l * (p-1)^k := by
    rw [← Nat.cast_inj (R := ℝ)]
    push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ q by omega)]
    exact he
  have hcop : Nat.Coprime q (q-1) :=
    (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  have hd : q^l ∣ p^k := ((hcop.pow_left l).pow_right l).dvd_of_dvd_mul_right
    (hprod.symm ▸ dvd_mul_right (q^l) ((p-1)^k))
  have hpp : 0 < p := by omega
  exact (not_lt_of_ge (Nat.le_of_dvd (pow_pos hpp k) hd))
    (lt_of_le_of_lt (Nat.pow_le_pow_right hpp hkl.le) (Nat.pow_lt_pow_left hpq hl.ne'))

theorem ratios_independent {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≠ q)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ((p:ℝ) / ((p:ℝ) - 1)) ^ k ≠ ((q:ℝ) / ((q:ℝ) - 1)) ^ l := by
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ratios_ordered hp h k l hl
  · exact Ne.symm (ratios_ordered hq h l k hk)

end Jose
