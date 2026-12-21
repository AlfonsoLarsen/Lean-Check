module
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Tactic.Ring

/-! Euler logarithmic derivatives over a field. Only formal coefficients are used. -/
@[expose] public section
namespace RowAI
namespace Formal
open PowerSeries
noncomputable section

variable {K : Type} [Field K]

/-- Coefficient of the negative Euler logarithmic derivative. -/
def ld (w : ℕ) (f : PowerSeries K) : K :=
  coeff w (-(X * derivative f) * f⁻¹)

lemma ld_mul (w : ℕ) {f g : PowerSeries K} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) :
    ld w (f * g) = ld w f + ld w g := by
  unfold ld
  rw [← map_add]
  congr 1
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.mul_inv_rev]
  calc
    _ = -(X * derivative f) * f⁻¹ * (g * g⁻¹) +
        -(X * derivative g) * g⁻¹ * (f * f⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ (by rw [hg]; exact one_ne_zero),
      PowerSeries.mul_inv_cancel _ (by rw [hf]; exact one_ne_zero), mul_one, mul_one]

@[simp] lemma ld_one (w : ℕ) : ld w (1 : PowerSeries K) = 0 := by
  simp [ld]

lemma ld_inv (w : ℕ) {f : PowerSeries K} (hf : constantCoeff f = 1) :
    ld w (f⁻¹) = -ld w f := by
  have h := ld_mul w hf (g := f⁻¹) (by simp [hf])
  rw [PowerSeries.mul_inv_cancel _ (by rw [hf]; exact one_ne_zero), ld_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma ld_pow (w : ℕ) {f : PowerSeries K} (hf : constantCoeff f = 1) (n : ℕ) :
    ld w (f ^ n) = n * ld w f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ld_mul w (by simp [hf]) hf, ih, Nat.cast_succ]
    ring

lemma ld_prod {ι : Type} (w : ℕ) (I : Finset ι) (f : ι → PowerSeries K)
    (hf : ∀ i ∈ I, constantCoeff (f i) = 1) :
    ld w (∏ i ∈ I, f i) = ∑ i ∈ I, ld w (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, constantCoeff (f j) = 1 := fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ld_mul w (hf i (Finset.mem_insert_self ..))
      (by rw [map_prod]; exact Finset.prod_eq_one h), ih h]

/-- A closed formula for the reciprocal of a single binomial. -/
lemma binom_inv (a : K) {n : ℕ} (hn : 0 < n) :
    (1 - C a * X^n : PowerSeries K)⁻¹ =
    mk (fun d => if n ∣ d then a^(d/n) else 0) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [zero_pow hn.ne'])]
  ext d
  rw [mul_sub, mul_one, ← mul_assoc]
  rw [map_sub, coeff_mk, coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_one]
  rcases lt_or_ge d n with h | h
  · rw [ite_eq_right h.not_ge]
    by_cases hd : d = 0
    · simp [hd]
    · simp [hd, show ¬n ∣ d from fun hh => h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hh)]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ite_eq_left h, Nat.add_sub_cancel_left, ite_eq_right (show n+e ≠ 0 by omega)]
    by_cases he : n ∣ e
    · rw [ite_eq_left (dvd_add (dvd_refl n) he), ite_eq_left he]
      obtain ⟨r, rfl⟩ := he
      rw [show n + n * r = n * (r + 1) by ring, Nat.mul_div_cancel_left _ hn,
        Nat.mul_div_cancel_left _ hn, pow_succ, sub_self]
    · have hne : ¬n ∣ n+e := fun hsum => he ((Nat.dvd_add_right (dvd_refl n)).mp hsum)
      rw [ite_eq_right hne, ite_eq_right he, zero_mul, sub_zero]

lemma ld_binom {w n : ℕ} (hw : 0 < w) (hn : 0 < n) (a : K) :
    ld w (1 - C a * X^n) = if n ∣ w then n * a^(w/n) else 0 := by
  have h : -(X * derivative (1 - C a * X^n : PowerSeries K)) =
      C (n:K) * (1 - (1 - C a * X^n)) := by
    rw [map_sub, derivative_one, derivative_C_mul_X_pow, zero_sub, mul_neg, neg_neg,
      map_mul, sub_sub_cancel]
    calc
      _ = C (n:K) * (C a * X^((n-1)+1)) := by rw [pow_succ]; ring
      _ = _ := by rw [Nat.sub_add_cancel hn]
  unfold ld
  rw [h, mul_assoc, sub_mul, one_mul, PowerSeries.mul_inv_cancel _ (by simp [zero_pow hn.ne']),
    coeff_C_mul, map_sub, binom_inv a hn, coeff_mk, coeff_one, ite_eq_right hw.ne', sub_zero]
  split <;> simp

lemma inv_support {f : PowerSeries K} {d N : ℕ}
    (hf : ∀ w < N, ¬ d ∣ w → coeff w f = 0) :
    ∀ w < N, ¬ d ∣ w → coeff w f⁻¹ = 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hwd
    rw [coeff_inv, ite_eq_right (show w ≠ 0 by rintro rfl; exact hwd (dvd_zero d))]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    have he : i+j = w := Finset.mem_antidiagonal.mp hij
    dsimp only
    split
    · rename_i hj
      by_cases hd : d ∣ i
      · rw [ih j hj (by omega) (fun h => hwd (he ▸ dvd_add hd h)), mul_zero]
      · rw [hf i (by omega) hd, zero_mul]
    · rfl

lemma ld_support {f : PowerSeries K} {d N : ℕ}
    (hf : ∀ w < N, ¬ d ∣ w → coeff w f = 0) :
    ∀ w < N, ¬ d ∣ w → ld w f = 0 := by
  intro w hw hwd
  rw [ld, coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have he : i+j = w := Finset.mem_antidiagonal.mp hij
  dsimp only
  by_cases hd : d ∣ i
  · rw [inv_support hf j (by omega) (fun h => hwd (he ▸ dvd_add hd h)), mul_zero]
  · cases i with
    | zero => exact (hd (dvd_zero d)).elim
    | succ i =>
      rw [map_neg, coeff_succ_X_mul, coeff_derivative, hf _ (by omega) hd]
      simp

end
end Formal
end RowAI
