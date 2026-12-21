module

public import Kepler.Denom
public import Kepler.IndexBudget
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Presupuesto multiplicativo para la ventana de razón 3/2

Se separan el denominador común a la potencia D y la expansión en las
dos variables. Los exponentes se comparan directamente en los naturales.
-/

@[expose] public section

namespace Kepler.Fib

theorem exponent_le {D L m : ℕ} (hD : 0 < D) (hm : 0 < m) :
    m ≤ D * 2 ^ L * m ∧ D ≤ D * 2 ^ L * m := by
  exact ⟨Nat.le_mul_of_pos_left _ (Nat.mul_pos hD (Nat.two_pow_pos L)),
    (Nat.le_mul_of_pos_right D (Nat.two_pow_pos L)).trans (Nat.le_mul_of_pos_right _ hm)⟩

theorem denom_power {R : ℝ} {a d D L k : ℕ} (hR : 2 ≤ R) (hd : (d : ℝ) ≤ R)
    (ha : (a : ℝ) ≤ R ^ step L k) (hD : 0 < D) (hm : 0 < step L k) :
    (a : ℝ) * ((d * prefixDen idx k : ℕ) : ℝ)^D ≤ R^(10 * (D * 2^L * step L k)) := by
  have hR₁ : 1 ≤ R := le_trans one_le_two hR
  have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
  have hprefix : (prefixDen idx k : ℝ) ≤ R ^ (8 * 2^L * step L k) := by
    calc
      _ ≤ (2 : ℝ) ^ (∑ i ∈ Finset.range k, idx i) := by exact_mod_cast prefixDen_le idx k
      _ ≤ R ^ (∑ i ∈ Finset.range k, idx i) := pow_le_pow_left₀ (by norm_num) hR _
      _ ≤ _ := pow_le_pow_right₀ hR₁ (sum_idx_step_eight L k hm)
  have hbase : ((d * prefixDen idx k : ℕ) : ℝ) ≤ R ^ (1 + 8 * 2^L * step L k) := by
    rw [Nat.cast_mul, pow_add, pow_one]
    exact mul_le_mul hd hprefix (Nat.cast_nonneg _) hR₀
  calc
    _ ≤ R ^ step L k * (R ^ (1 + 8 * 2^L * step L k)) ^ D :=
      mul_le_mul ha (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase D)
        (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hR₀ _)
    _ = R ^ (step L k + D + 8 * (D * 2^L * step L k)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ hR₁
      have h := exponent_le (L := L) hD hm
      omega

theorem eval_power {R A : ℝ} {D L k : ℕ} (hR : 2 ≤ R) (hA : A ≤ R ^ step L k)
    (hD : 0 < D) (hm : 0 < step L k) :
    A * (R ^ (2 * step L k)) ^ (D * 2^L) * R^D ≤ R^(4 * (D * 2^L * step L k)) := by
  have hR₁ : 1 ≤ R := le_trans one_le_two hR
  have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
  calc
    _ ≤ R ^ step L k * (R ^ (2 * step L k)) ^ (D * 2^L) * R^D :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (pow_nonneg (pow_nonneg hR₀ _) _)) (pow_nonneg hR₀ _)
    _ = R ^ (step L k + 2 * (D * 2^L * step L k) + D) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ hR₁
      have h := exponent_le (L := L) hD hm
      omega

end Kepler.Fib
