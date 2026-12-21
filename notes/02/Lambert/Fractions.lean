module

public import Lambert.Basic

/-!
# Fracciones de crecimiento subexponencial

Los desfases en base entera introducen denominadores. Aquí los controlamos
en el anillo de fracciones de los gérmenes enteros lentos y limpiamos de
una vez los denominadores de una familia finita de coeficientes.
-/

@[expose] public section

open Filter Topology Kepler.Moving
namespace Kepler.Lambert
noncomputable section

/-- Fracciones de gérmenes enteros cuyo crecimiento es lento en toda inmersión. -/
def Fr (u : ℕ → ℕ) (hu : StrictMono u) (E : Subfield ℝ) [NumberField E] : Subring H where
  carrier := {x | ∃ d ∈ R u hu E, d ≠ 0 ∧ d * x ∈ R u hu E}
  zero_mem' := ⟨1, one_mem _, one_ne_zero, by rw [one_mul]; exact zero_mem _⟩
  one_mem' := ⟨1, one_mem _, one_ne_zero, by rw [one_mul]; exact one_mem _⟩
  neg_mem' := by
    rintro x ⟨d, hd, hd0, hdx⟩
    exact ⟨d, hd, hd0, by rw [mul_neg]; exact neg_mem hdx⟩
  mul_mem' := by
    rintro x y ⟨d, hd, hd0, hdx⟩ ⟨e, he, he0, hey⟩
    refine ⟨d * e, mul_mem hd he, mul_ne_zero hd0 he0, ?_⟩
    rw [mul_mul_mul_comm]
    exact mul_mem hdx hey
  add_mem' := by
    rintro x y ⟨d, hd, hd0, hdx⟩ ⟨e, he, he0, hey⟩
    refine ⟨d * e, mul_mem hd he, mul_ne_zero hd0 he0, ?_⟩
    rw [mul_add, mul_assoc, mul_assoc, mul_left_comm d e x]
    exact add_mem (mul_mem he hdx) (mul_mem hd hey)

theorem mem_Fr_iff {u : ℕ → ℕ} {hu : StrictMono u} {E : Subfield ℝ} [NumberField E]
    {x : H} : x ∈ Fr u hu E ↔ ∃ d ∈ R u hu E, d ≠ 0 ∧ d * x ∈ R u hu E :=
  Iff.rfl

theorem Fr_le_S (u : ℕ → ℕ) (hu : StrictMono u) (E : Subfield ℝ) [NumberField E] :
    Fr u hu E ≤ S u hu := by
  intro x hx
  obtain ⟨d, hd, hd0, hdx⟩ := mem_Fr_iff.mp hx
  have h := mul_mem (inv_mem_S hd hd0) (R_le_S u hu E hdx)
  rwa [inv_mul_cancel_left₀ hd0] at h

theorem inv_Fr_mem_S {u : ℕ → ℕ} {hu : StrictMono u} {E : Subfield ℝ} [NumberField E]
    {x : H} (hx : x ∈ Fr u hu E) (hne : x ≠ 0) : x⁻¹ ∈ S u hu := by
  obtain ⟨d, hd, hd0, hdx⟩ := mem_Fr_iff.mp hx
  apply Fr_le_S u hu E
  refine mem_Fr_iff.mpr ⟨d * x, hdx, mul_ne_zero hd0 hne, ?_⟩
  rwa [mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Un solo denominador para todos los coeficientes de la matriz auxiliar. -/
theorem clear_aux {u : ℕ → ℕ} {hu : StrictMono u} {E : Subfield ℝ} [NumberField E]
    {m n : ℕ} {P : Fin m → Fin n → H} (hP : ∀ i j, P i j ∈ Fr u hu E) :
    ∃ d ∈ R u hu E, d ≠ 0 ∧ ∀ i j, d * P i j ∈ R u hu E := by
  have h (s : Finset (Fin m × Fin n)) :
      ∃ d ∈ R u hu E, d ≠ 0 ∧ ∀ a ∈ s, d * P a.1 a.2 ∈ R u hu E := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨d, hd, hd0, hdP⟩ := ih
      obtain ⟨e, he, he0, heP⟩ := mem_Fr_iff.mp (hP a.1 a.2)
      refine ⟨d * e, mul_mem hd he, mul_ne_zero hd0 he0, ?_⟩
      intro b hb
      rw [mul_assoc]
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact mul_mem hd heP
      · rw [mul_left_comm]
        exact mul_mem he (hdP b hb)
  obtain ⟨d, hd, hd0, hdP⟩ := h Finset.univ
  exact ⟨d, hd, hd0, fun i j => hdP (i,j) (Finset.mem_univ _)⟩

end
end Kepler.Lambert
