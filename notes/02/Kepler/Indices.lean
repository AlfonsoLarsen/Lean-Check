module

public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Ventanas de índices en la razón 3/2

El índice `k = 0` corresponde al primer término, de exponente dos. La
escala doble mantiene pares los pesos del bloque y deja impar el siguiente.
-/

@[expose] public section

open Filter

namespace Kepler.Fib

def idx (k : ℕ) : ℕ := 3 ^ (k + 2) / 2 ^ (k + 2)

def scale (L : ℕ) : ℕ := 2 ^ (L + 1)

def weight (L j : ℕ) : ℕ := 3 ^ j * 2 ^ (L + 1 - j)

def step (L k : ℕ) : ℕ := idx k / scale L

def offset (L k j : ℕ) : ℕ := idx (k + j) - step L k * weight L j

theorem scale_pos (L : ℕ) : 0 < scale L := Nat.two_pow_pos _

theorem weight_pos (L j : ℕ) : 0 < weight L j := by
  unfold weight
  positivity

theorem idx_ge_two (k : ℕ) : 2 ≤ idx k := by
  unfold idx
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k.succ + 2 = k + 2 + 1 by omega, pow_succ 2 (k + 2), pow_succ 3 (k + 2)]
    omega

theorem idx_strictMono : StrictMono idx := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h₁ : idx k * 2 ^ (k + 2) ≤ 3 ^ (k + 2) := Nat.div_mul_le_self _ _
  have h₂ : 2 * 2 ^ (k + 2) ≤ 3 ^ (k + 2) :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (idx_ge_two k)
  change idx k + 1 ≤ 3 ^ (k + 1 + 2) / 2 ^ (k + 1 + 2)
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ 2 (k + 2), pow_succ 3 (k + 2)]
  nlinarith

theorem idx_tendsto : Tendsto idx atTop atTop := idx_strictMono.tendsto_atTop

theorem step_tendsto (L : ℕ) : Tendsto (step L) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  exact (tendsto_atTop.mp idx_tendsto (n * scale L)).mono fun _ h =>
    (Nat.le_div_iff_mul_le (scale_pos L)).mpr h

theorem step_eq (L k : ℕ) :
    step L k = 3 ^ (k + 2) / (2 ^ (k + 2) * scale L) := by
  unfold step idx
  exact Nat.div_div_eq_div_mul _ _ _

theorem weight_mul_pow {L j : ℕ} (hj : j ≤ L + 1) :
    weight L j * 2 ^ j = 3 ^ j * scale L := by
  unfold weight scale
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

theorem idx_window {L j : ℕ} (k : ℕ) (hj : j ≤ L + 1) :
    idx (k + j) = 3 ^ (k + 2) * weight L j / (2 ^ (k + 2) * scale L) := by
  unfold idx weight scale
  rw [show k + j + 2 = k + 2 + j by omega, pow_add 3 (k + 2) j, pow_add 2 (k + 2) j,
    ← Nat.mul_div_mul_right _ _ (Nat.two_pow_pos (L + 1 - j)),
    mul_assoc, mul_assoc (2 ^ (k + 2)), ← pow_add 2 j _, Nat.add_sub_of_le hj]

theorem mul_div_bounds (a w : ℕ) {b : ℕ} (hb : 0 < b) (hw : 0 < w) :
    a / b * w ≤ a * w / b ∧ a * w / b < a / b * w + w := by
  constructor
  · apply (Nat.le_div_iff_mul_le hb).mpr
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right w (Nat.div_mul_le_self _ _)
  · apply (Nat.div_lt_iff_lt_mul hb).mpr
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_div_mul_add (a := a) hb) hw
    rwa [Nat.add_mul, Nat.mul_right_comm (a / b), Nat.mul_comm b w,
      ← Nat.add_mul] at h

theorem idx_bounds {L j : ℕ} (k : ℕ) (hj : j ≤ L + 1) :
    step L k * weight L j ≤ idx (k + j) ∧
      idx (k + j) < step L k * weight L j + weight L j := by
  rw [idx_window k hj, step_eq]
  exact mul_div_bounds _ _ (Nat.mul_pos (Nat.two_pow_pos _) (scale_pos L)) (weight_pos L j)

theorem idx_decomp {L j : ℕ} (k : ℕ) (hj : j ≤ L + 1) :
    idx (k + j) = step L k * weight L j + offset L k j :=
  (Nat.add_sub_of_le (idx_bounds k hj).1).symm

theorem offset_lt {L j : ℕ} (k : ℕ) (hj : j ≤ L + 1) :
    offset L k j < weight L j := by
  unfold offset
  have h := idx_bounds k hj
  omega

theorem weight_even {L j : ℕ} (hj : j ≤ L) : Even (weight L j) := by
  unfold weight
  exact (even_two.pow_of_ne_zero (show L + 1 - j ≠ 0 by omega)).mul_left _

theorem weight_last (L : ℕ) : weight L (L + 1) = 3 ^ (L + 1) := by
  simp [weight]

theorem weight_last_odd (L : ℕ) : Odd (weight L (L + 1)) := by
  rw [weight_last]
  exact (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow

/-- Sobre una única subsucesión creciente quedan fijos todos los residuos y
las paridades de los índices. Se incluye el primer término omitido. -/
theorem exists_frozen_window (L : ℕ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ n j : ℕ, j ≤ L + 1 →
        offset L (σ n) j = offset L (σ 0) j ∧
        idx (σ n + j) % 2 = idx (σ 0 + j) % 2 := by
  let color (k : ℕ) (j : Fin (L + 2)) : Fin (weight L j.val) × Fin 2 :=
    (⟨offset L k j.val, offset_lt k (show j.val ≤ L + 1 from Nat.le_of_lt_succ j.isLt)⟩,
      ⟨idx (k + j.val) % 2, Nat.mod_lt _ (by decide)⟩)
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber color
  have hfreq : ∃ᶠ k in atTop, color k = c := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨k, hk, hn⟩ := (Set.infinite_coe_iff.mp hc).exists_notMem_finite
      (Set.finite_lt_nat N)
    exact ⟨k, le_of_not_gt hn, hk⟩
  obtain ⟨σ, hσ, heq⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨σ, hσ, fun n j hj => ?_⟩
  have he := congrFun ((heq n).trans (heq 0).symm) (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (L + 2))
  exact ⟨congrArg (fun p => p.1.val) he, congrArg (fun p => p.2.val) he⟩

end Kepler.Fib
