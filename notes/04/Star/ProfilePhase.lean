module
public import Star.Periodic

/-! An explicit phase criterion. Only one anchor progression is needed.
Its block ratio is a nonintegral rational number. -/
@[expose] public section
open Seam Filter Topology Kepler.Moving
namespace Star
variable {u : ℕ → ℕ} {p : ℕ} {ρ : ℕ → ℝ}

/-- If every phase expands strictly, the prefix mass bound and divergence
of the gaps follow without any prescribed rate of convergence. -/
theorem powers_phase_sum
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i) (hpos : 0 < p)
    (hl : ∀ j, Tendsto (fun k => (u (p*k+j):ℝ) / u (p*k)) atTop (𝓝 (ρ j)))
    (hr : ∀ j, ∃ x y : ℕ, 0 < y ∧ ρ j = (x:ℝ)/y)
    (hstep : ∀ i < p, ρ i < ρ (i+1))
    (r : ℚ) (h1 : 1 < r) (hn : ¬ ∃ z : ℤ, (z:ℚ) = r) (he : ρ p = (r:ℝ)) :
    Transcendental ℚ (∑' k, α ^ u k) := by
  have hρ (i : ℕ) : 0 < ρ i := by
    apply lt_of_lt_of_le zero_lt_one
    apply ge_of_tendsto' (hl i)
    intro k
    rw [one_le_div (Nat.cast_pos.mpr (hp _))]
    exact Nat.cast_le.mpr (hu.monotone (Nat.le_add_right _ _))
  let t := fun i => ρ (i+1)/ρ i
  have ht (i : ℕ) (hi : i < p) : 1 < t i := (one_lt_div (hρ i)).mpr (hstep i hi)
  have hnext (i : ℕ) (_ : i < p) :
      Tendsto (fun k => (u (p*k+i+1):ℝ) / u (p*k+i)) atTop (𝓝 (t i)) := by
    refine ((hl (i+1)).div (hl i) (hρ i).ne').congr' (Eventually.of_forall fun k => ?_)
    simp only [Pi.div_apply, div_div_div_cancel_right₀ (show (u (p*k):ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (hp (p*k)).ne'),
      Nat.add_assoc]
  obtain ⟨_,hd⟩ := growth_of_phases hu hp hpos t ht hnext
  obtain ⟨a,b,hab,hb,hc,hq⟩ := fixed_ratio_parts r h1 hn
  exact profile_powers α ha ha0 ha1 u hu hp hpos hab hb hc ρ hl hr (he.trans hq.symm) hd

end Star
