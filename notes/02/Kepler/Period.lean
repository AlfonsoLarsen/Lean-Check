module

public import Kepler.Core

/-!
# Media de una fila sobre períodos completos

Para un bloque de longitud `a`, cada residuo de `Q * (t + 1)` módulo `a` es
múltiplo de `g = gcd a Q`. Al sumar el número de subperíodo, entre cero y
`g - 1`, obtenemos una permutación de `range a` que domina esos residuos.
-/

@[expose] public section

open Finset

namespace Kepler

theorem residue_permutation {a Q : ℕ} (ha : 0 < a) :
    ∃ f : ℕ → ℕ, (range a).image f = range a ∧ Set.InjOn f ↑(range a) ∧
      ∀ t, Q * (t + 1) % a ≤ f t := by
  let g := a.gcd Q
  let d := a / g
  let r (t : ℕ) := Q * (t + 1) % a
  let f (t : ℕ) := r t + t / d
  have hga : g ∣ a := Nat.gcd_dvd_left a Q
  have hgr (t : ℕ) : g ∣ r t :=
    (Nat.dvd_mod_iff hga).mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a Q) _)
  have hdiv {t : ℕ} (ht : t < a) : t / d < g := by
    apply Nat.div_lt_of_lt_mul
    rwa [show d * g = a from Nat.div_mul_cancel hga]
  have hrecover {t : ℕ} (ht : t < a) : f t % g = t / d := by
    rw [show f t = r t + t / d from rfl, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hgr t),
      zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hdiv ht)]
  have hinj : Set.InjOn f ↑(range a) := by
    intro i hi j hj hij
    have heq : i / d = j / d := by
      rw [← hrecover (mem_range.mp hi), ← hrecover (mem_range.mp hj), hij]
    have hr : Q * (i + 1) ≡ Q * (j + 1) [MOD a] := by
      change r i = r j
      change r i + i / d = r j + j / d at hij
      rw [heq] at hij
      exact Nat.add_right_cancel hij
    exact Nat.ext_div_modEq heq ((hr.cancel_left_div_gcd ha).add_right_cancel' 1)
  refine ⟨f, ?_, hinj, fun t ↦ Nat.le_add_right (r t) (t / d)⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    have hrt : r t < a := Nat.mod_lt _ ha
    have hgap : g ≤ a - r t :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hrt) (Nat.dvd_sub hga (hgr t))
    have hsmall := hdiv (mem_range.mp ht)
    apply mem_range.mpr
    change r t + t / d < a
    omega
  · exact (card_image_of_injOn hinj).symm.le

theorem sum_rem_block {b a Q : ℕ} (hb : 2 ≤ b) (ha : 0 < a) :
    (∑ t ∈ range a, remRow b a (Q * (t + 1))) ≤ 1 := by
  obtain ⟨f, hf, hinj, hdom⟩ := residue_permutation (Q := Q) ha
  have hb₂ : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₁ : 1 < (b : ℝ) := lt_of_lt_of_le one_lt_two hb₂
  have hden : 0 < (b : ℝ) ^ a - 1 := sub_pos.mpr (one_lt_pow₀ hb₁ ha.ne')
  simp only [remRow, div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ hden, one_mul]
  calc
    _ ≤ ∑ t ∈ range a, (b : ℝ) ^ f t := by
      refine sum_le_sum fun t _ ↦ ?_
      exact (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ hb₁.le (hdom t))
    _ = ∑ i ∈ range a, (b : ℝ) ^ i := by
      rw [← sum_image (f := fun i ↦ (b : ℝ) ^ i) hinj, hf]
    _ ≤ (∑ i ∈ range a, (b : ℝ) ^ i) * ((b : ℝ) - 1) := by
      exact le_mul_of_one_le_right (sum_nonneg fun i _ ↦ by positivity) (by linarith)
    _ = (b : ℝ) ^ a - 1 := geom_sum_mul _ _

/-- Cota para la suma de los restos de una fila sobre cualquier múltiplo
de su longitud. El paso `Q` puede tener factores comunes con `a`. -/
theorem sum_rem_period {b a Q T : ℕ} (hb : 2 ≤ b) (ha : 0 < a) (hT : a ∣ T) :
    (∑ t ∈ range T, remRow b a (Q * (t + 1))) ≤ (T : ℝ) / (a : ℝ) := by
  obtain ⟨m, rfl⟩ := hT
  have ha₀ : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ ha₀]
  induction m with
  | zero => simp
  | succ m ih =>
    have hshift (t : ℕ) :
        remRow b a (Q * (a * m + t + 1)) = remRow b a (Q * (t + 1)) := by
      unfold remRow
      rw [add_assoc, mul_add, mul_left_comm Q a m, Nat.mul_add_mod_self_left]
    rw [Nat.mul_succ, sum_range_add, Nat.cast_succ]
    simp_rw [hshift]
    exact add_le_add ih (sum_rem_block hb ha)

end Kepler
