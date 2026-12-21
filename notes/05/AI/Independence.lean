module
public import AI.Obstruction
public import AI.Forward
public import AI.Free
public import AI.Dependent
public import AI.Finish

/-! Algebraic independence of the product and the signed partial-product sum. -/
@[expose] public section
open Seam Filter Topology
namespace SeamAI

theorem signs_core : SignsCore := by
  intro E _ α u σ A b P h
  have claim : ∃ (U : Ultrafilter ℕ) (g : Frame U u) (m : ℕ),
      Room (subK g E) (S g E) (scale U α u (b^m))
        (orbit U α u σ 0 0) (orbit U α u σ 0 1) := by
    obtain ⟨U,g⟩ := Star.default_frame h.hu h.hp
    by_cases hv : Free (subK g E) (S g E) (orbit U α u σ 0 0) ∨
        Free (subK g E) (S g E) (orbit U α u σ 0 1)
    · exact ⟨U,g,free_room h g hv⟩
    · exact dependent_room h g (not_or.mp hv).1 (not_or.mp hv).2
  obtain ⟨U,g,m,he⟩ := claim
  exact no_room g h.ha h.ha1 h.hb h.hc (orbit U α u σ 0) he
    (fun F hf hz _ hl hp => forward h g F hf hz hl hp)

/-- No restriction on gaps between the two signs. -/
theorem signs_algebraic_independent {α : ℂ} {u : ℕ → ℕ} {σ : ℕ → ℂ}
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hs : ∀ k, σ k = 1 ∨ σ k = -1)
    (hpos : ∃ᶠ k in atTop, σ k = 1) (hneg : ∃ᶠ k in atTop, σ k = -1) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![∏' k, (1 + α ^ u k),
        ∑' k, σ k * α ^ u k * ∏ i ∈ Finset.range k, (1 + α ^ u i)] :=
  signs_goal_iff.mp (signs_of_core signs_core ha ha0 ha1 hu hp r hr hn hl hs hpos hneg)

end SeamAI
