module

public import AI.Data
public import Star.Masks

/-! Reduction of the signed product problem to exact data over one number field. -/

@[expose] public section
open Filter Topology MvPolynomial
namespace SeamAI

theorem signs_of_core (core : SignsCore) {α : ℂ} {u : ℕ → ℕ} {σ : ℕ → ℂ}
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hs : ∀ k, σ k = 1 ∨ σ k = -1)
    (hpos : ∃ᶠ k in atTop, σ k = 1) (hneg : ∃ᶠ k in atTop, σ k = -1) :
    SignsGoal α u σ := by
  by_contra h
  obtain ⟨F,hF0,hF,hder⟩ := signs_witness ha ha0 ha1 hu hp r hr hn hl hs hpos hneg h
  obtain ⟨a,b,hab,hb,hc,heq⟩ := Seam.fixed_ratio_parts r hr hn
  rw [← heq] at hl
  let A := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let E := A.toSubfield
  let : NumberField E := (show NumberField A from {})
  let x : E := ⟨α,IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hx : x ≠ 0 := fun e => ha0 (congrArg E.subtype e)
  have hmem (k : ℕ) : σ k ∈ E := by
    rcases hs k with e | e
    · rw [e]; exact E.one_mem
    · rw [e]; exact E.neg_mem E.one_mem
  let s : ℕ → E := fun k => ⟨σ k,hmem k⟩
  have hsg (k : ℕ) : s k = 1 ∨ s k = -1 := by
    rcases hs k with e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)
  exact core E x u s a b F ⟨hx,ha1,hu,hp,hsg,hab,hb,hc,hl,hF0,hF,hder⟩

end SeamAI
