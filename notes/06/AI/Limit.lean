module

public import Star.Escape
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Evaluating a rational polynomial near a limit

Evaluation at germs commutes with evaluation of representatives. A polynomial
vanishing at the limit is divisible by every common precision of the coordinates.
A polynomial not vanishing there gives a unit in the growth ring.
-/

@[expose] public section

open Filter Topology Kepler.Moving MvPolynomial Seam
namespace SeamAI
noncomputable section

theorem signs_charZero (U : Ultrafilter ℕ) (E : Subfield ℂ) : CharZero (H U E) := by
  let emb : E →+* H U E := (Seam.mk U).comp (Pi.constRingHom ℕ E)
  exact ⟨fun {m n} h => Nat.cast_injective (R := E) (emb.injective
    (by rw [map_natCast,map_natCast,h]))⟩

variable {ι : Type*} {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ}

/-- Pointwise evaluation on representatives, followed by inclusion into ℂ. -/
theorem coe_aeval_rat (x : ι → E) (F : MvPolynomial ι ℚ) :
    ((aeval x F : E) : ℂ) = aeval (fun j => (x j : ℂ)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C]
    exact map_ratCast E.subtype c
  | add p q hp hq => rw [map_add, map_add, Subfield.coe_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X, aeval_X, Subfield.coe_mul, hp]

/-- The evaluation error is bounded by a constant times the common error.
The constant is independent of the index k. -/
theorem aeval_bound_rat {z : ι → ℕ → ℂ} {v : ι → ℂ} {c : ℝ} {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (ht' : ∀ k, t k ≤ 1)
    (hz : ∀ j, ∀ᶠ k in atTop, ‖z j k - v j‖ ≤ c * t k) (F : MvPolynomial ι ℚ) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ‖aeval (fun j => z j k) F - aeval v F‖ ≤ B * t k := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0, Eventually.of_forall fun _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b, ?_⟩
    filter_upwards [ha,hb] with k h1 h2
    rw [map_add, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  | mul_X p j hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a * (|c| + ‖v j‖) + ‖aeval v p‖ * c, ?_⟩
    filter_upwards [ha,hz j] with k h1 h2
    have hj : ‖z j k‖ ≤ |c| + ‖v j‖ := by
      refine (norm_le_norm_sub_add _ _).trans (add_le_add_left (h2.trans ?_) _)
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (ht k)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (ht' k))
    rw [map_mul, map_mul, aeval_X, aeval_X]
    rw [show aeval (fun i => z i k) p * z j k - aeval v p * v j =
        (aeval (fun i => z i k) p - aeval v p) * z j k + aeval v p * (z j k - v j) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, add_mul, mul_right_comm a, mul_assoc ‖aeval v p‖]
    exact add_le_add (mul_le_mul h1 hj (norm_nonneg _) ((norm_nonneg _).trans h1))
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

theorem aeval_tendsto_rat {z : ι → ℕ → E} {v : ι → ℂ}
    (hz : ∀ j, Tendsto (fun k => (z j k : ℂ)) atTop (𝓝 (v j))) (F : MvPolynomial ι ℚ) :
    Tendsto (fun k => ((aeval (fun j => z j k) F : E) : ℂ)) atTop (𝓝 (aeval v F)) := by
  simp only [coe_aeval_rat]
  induction F using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact tendsto_const_nhds
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul, aeval_X]; exact hp.mul (hz j)

variable [CharZero (H U E)]

theorem mk_aeval_rat (z : ι → ℕ → E) (F : MvPolynomial ι ℚ) :
    aeval (fun j => Seam.mk U (z j)) F =
      Seam.mk U (fun k => aeval (fun j => z j k) F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    let emb : E →+* H U E := (Seam.mk U).comp (Pi.constRingHom ℕ E)
    exact (map_ratCast emb c).symm
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rfl
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, hp]
    rfl

theorem signs_scaled_limit (g : Frame U u) {α : E} (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {q w : ℕ} (_hq : 0 < q) {z : ι → ℕ → E} {v : ι → ℂ} {C : ℝ}
    (hz : ∀ j, ∀ᶠ k in atTop, ‖(z j k : ℂ) - v j‖ ≤ C * ‖(α : ℂ)‖ ^ ((u k / q)*w))
    (F : MvPolynomial ι ℚ) (hF : aeval v F = 0) :
    Scaled (S g E) (scale U α u q) w (aeval (fun j => Seam.mk U (z j)) F) := by
  let x := fun k => α ^ (u k / q)
  let f := fun k => aeval (fun j => z j k) F
  let y := fun k => f k / (x k)^w
  obtain ⟨B,hB⟩ := aeval_bound_rat (z := fun j k => (z j k:ℂ))
    (t := fun k => ‖(α:ℂ)‖^((u k/q)*w)) (fun _ => pow_nonneg (norm_nonneg _) _)
    (fun _ => pow_le_one₀ (norm_nonneg _) ha1.le) hz F
  rw [mk_aeval_rat]
  refine ⟨Seam.mk U y, (mem_S g).mpr (slow_const g B ?_), ?_⟩
  · filter_upwards [hB.filter_mono g.up] with k hk
    rw [hF, sub_zero] at hk
    simp only [y, f, x, Subfield.coe_div, coe_aeval_rat, val_pow, norm_div, norm_pow, ← pow_mul]
    exact (div_le_iff₀ (pow_pos (norm_pos_alpha ha) _)).mpr hk
  · change Seam.mk U f = (Seam.mk U x)^w * Seam.mk U y
    rw [← map_pow, ← map_mul]
    apply congrArg (Seam.mk U)
    funext k
    exact (mul_div_cancel₀ _ (pow_ne_zero w (pow_ne_zero _ ha))).symm

theorem signs_unit_limit (g : Frame U u) {z : ι → ℕ → E} {v : ι → ℂ}
    (hz : ∀ j, Tendsto (fun k => (z j k : ℂ)) atTop (𝓝 (v j)))
    (F : MvPolynomial ι ℚ) (hF : aeval v F ≠ 0) :
    aeval (fun j => Seam.mk U (z j)) F ∈ S g E ∧
      (aeval (fun j => Seam.mk U (z j)) F)⁻¹ ∈ S g E ∧
      aeval (fun j => Seam.mk U (z j)) F ≠ 0 := by
  rw [mk_aeval_rat]
  exact Star.unit_lim g (aeval_tendsto_rat hz F) hF

end
end SeamAI
