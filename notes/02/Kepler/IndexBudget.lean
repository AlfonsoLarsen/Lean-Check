module

public import Kepler.Indices

/-!
# Costo de los prefijos y del primer peso omitido

Las cotas son enteras. El término constante antes de dividir por la potencia
de dos absorbe los errores de redondeo de todos los índices del prefijo.
-/

@[expose] public section

namespace Kepler.Fib

/-- La suma de los índices anteriores cuesta a lo sumo dos veces el índice actual. -/
theorem sum_idx_le_two (k : ℕ) : (∑ i ∈ Finset.range k, idx i) ≤ 2 * idx k := by
  have haux (l : ℕ) :
      ((∑ i ∈ Finset.range l, idx i) + 2) * 2 ^ (l + 2) ≤ 2 * 3 ^ (l + 2) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hl : idx l * 2 ^ (l + 2) ≤ 3 ^ (l + 2) := Nat.div_mul_le_self _ _
      rw [Finset.sum_range_succ, show l.succ + 2 = l + 2 + 1 by omega,
        pow_succ 2 (l + 2), pow_succ 3 (l + 2)]
      nlinarith
  have hk : 3 ^ (k + 2) < idx k * 2 ^ (k + 2) + 2 ^ (k + 2) :=
    Nat.lt_div_mul_add (Nat.two_pow_pos _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (k + 2))
  nlinarith [haux k]

/-- La ventana puede elegirse antes de extraer la subsucesión. -/
theorem exists_weight_last_gt (N : ℕ) :
    ∃ L : ℕ, N * scale L < weight L (L + 1) := by
  refine ⟨N + 2, ?_⟩
  rw [weight_last]
  have hN : N < idx (N + 1) := idx_strictMono.id_le (N + 1)
  have hpow : idx (N + 1) * 2 ^ (N + 1 + 2) ≤ 3 ^ (N + 1 + 2) :=
    Nat.div_mul_le_self _ _
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hN (scale_pos (N + 2))) hpow

/-- Presupuesto de los errores de redondeo en un único paso. -/
theorem idx_next_bounds (k : ℕ) :
    3 * idx k ≤ 2 * idx (k + 1) + 1 ∧ 2 * idx (k + 1) ≤ 3 * idx k + 2 := by
  have h₁ : idx k * 2 ^ (k + 2) ≤ 3 ^ (k + 2) := Nat.div_mul_le_self _ _
  have h₂ : 3 ^ (k + 2) < idx k * 2 ^ (k + 2) + 2 ^ (k + 2) :=
    Nat.lt_div_mul_add (Nat.two_pow_pos _)
  have h₃ : idx (k + 1) * 2 ^ (k + 1 + 2) ≤ 3 ^ (k + 1 + 2) := Nat.div_mul_le_self _ _
  have h₄ : 3 ^ (k + 1 + 2) < idx (k + 1) * 2 ^ (k + 1 + 2) + 2 ^ (k + 1 + 2) :=
    Nat.lt_div_mul_add (Nat.two_pow_pos _)
  rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ 2 (k + 2), pow_succ 3 (k + 2)] at h₃ h₄
  have h₅ : 3 * idx k < 2 * idx (k + 1) + 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (k + 2))
    nlinarith
  have h₆ : 2 * idx (k + 1) < 3 * idx k + 3 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (k + 2))
    nlinarith
  omega

theorem sum_idx_le (k : ℕ) : (∑ i ∈ Finset.range k, idx i) ≤ 4 * idx k + 4 := by
  have := sum_idx_le_two k
  omega

theorem idx_le_step (L k : ℕ) (h : 0 < step L k) :
    idx k ≤ 2 * scale L * step L k := by
  have hdiv : idx k < step L k * scale L + scale L :=
    Nat.lt_div_mul_add (scale_pos L)
  have hmul : scale L ≤ step L k * scale L := Nat.le_mul_of_pos_left _ h
  rw [mul_assoc, mul_comm (scale L) (step L k)]
  omega

theorem sum_idx_step_eight (L k : ℕ) (h : 0 < step L k) :
    (∑ i ∈ Finset.range k, idx i) ≤ 8 * 2 ^ L * step L k := by
  calc
    _ ≤ 2 * idx k := sum_idx_le_two k
    _ ≤ 2 * (2 * scale L * step L k) := Nat.mul_le_mul_left _ (idx_le_step L k h)
    _ = _ := by unfold scale; rw [pow_succ]; ring

theorem sum_idx_step (L k : ℕ) (h : 0 < step L k) :
    (∑ i ∈ Finset.range k, idx i) ≤ 32 * 2 ^ L * step L k := by
  exact (sum_idx_step_eight L k h).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 32)))

end Kepler.Fib
