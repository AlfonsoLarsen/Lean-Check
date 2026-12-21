module

public import Seam.Data

/-! # Truncación rectangular de la cola -/

@[expose] public section
open Filter Topology

namespace Seam

/-- El error contiene la cola desde la fila `k+J` y los restos de Taylor
de orden `d` de las `J` filas previas. -/
theorem rectangle {E : Subfield ℂ} [NumberField E] {α s : E} {u : ℕ → ℕ}
    {z : ℕ → E} {c : ℕ → ℕ → E} (h : Bounds α s u z c)
    (ha1 : ‖(α : ℂ)‖ < 1) (hu : StrictMono u) (J d : ℕ) :
    ∃ C : ℝ, ∀ᶠ k in atTop,
      ‖((part s z k - ∑ p ∈ box J d, summand α u c p k : E) : ℂ)‖ ≤
        C * (‖(α : ℂ)‖ ^ u (k+J) + ‖(α : ℂ)‖ ^ (d * u k)) := by
  obtain ⟨A, hA⟩ := h.series
  obtain ⟨B, hB⟩ := h.taylor d
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  refine ⟨max A ((J : ℝ) * |B|), ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  let R (j : ℕ) := z (k+j) - ∑ i ∈ Finset.range d, c (k+j) i * α^(i*u (k+j))
  have he : part s z k - ∑ p ∈ box J d, summand α u c p k =
      part s z (k+J) + ∑ j ∈ Finset.range J, R j := by
    unfold part box R
    rw [Finset.sum_product, Finset.sum_range_add, Finset.sum_sub_distrib]
    simp only [summand]
    ring
  have hR (j : ℕ) (_hj : j ∈ Finset.range J) :
      ‖R j‖ ≤ |B| * ‖(α : ℂ)‖ ^ (d * u k) := by
    apply (hN (k+j) (hk.trans (Nat.le_add_right _ _))).trans
    apply (mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg (norm_nonneg _) _)).trans
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact pow_le_pow_of_le_one (norm_nonneg _) ha1.le
      (Nat.mul_le_mul_left d (hu.monotone (Nat.le_add_right _ _)))
  have hsum : ‖∑ j ∈ Finset.range J, R j‖ ≤ (J : ℝ) * |B| * ‖(α : ℂ)‖ ^ (d * u k) := by
    apply (norm_sum_le _ _).trans
    simpa only [Finset.card_range, nsmul_eq_mul, mul_assoc] using
      (Finset.range J).sum_le_card_nsmul (fun j => ‖R j‖) _ hR
  rw [he, mul_add]
  apply (norm_add_le (part s z (k+J)) _).trans
  exact add_le_add
    ((hA _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)))
    (hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg _) _)))

end Seam
