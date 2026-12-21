module

public import AI.MomentData
public import Star.Masks

/-! Reducing independence of two moments to exact data over a number field. -/

@[expose] public section
open Filter Topology MvPolynomial
namespace SeamAI

theorem moments_of_core (core : MomentCore) {α : ℂ} {u : ℕ → ℕ} {s t : ℕ}
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hs : s < t) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![moment α u s, moment α u t] := by
  rw [← Algebra.IsAlgebraic.algebraicIndependent_iff ℚ _]
  by_contra h
  have ht (i : ℕ) : Transcendental ℚ (moment α u i) := by
    simpa only [Finset.sum_singleton,one_mul] using
      moment_combination α ha ha0 ha1 u hu hp r hr hn hl {i} (fun _ => 1)
        (fun _ => isAlgebraic_one) ⟨i,Finset.mem_singleton_self i,one_ne_zero⟩
  have hpair (i : Fin 2) : Transcendental ℚ (![moment α u s, moment α u t] i) := by
    fin_cases i
    · exact ht s
    · exact ht t
  obtain ⟨F,hF0,hF,hder⟩ := signs_minimal_relation hpair h
  obtain ⟨a,b,hab,hb,hc,heq⟩ := Seam.fixed_ratio_parts r hr hn
  rw [← heq] at hl
  let A := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let E := A.toSubfield
  let : NumberField E := (show NumberField A from {})
  let x : E := ⟨α,IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hx : x ≠ 0 := fun e => ha0 (congrArg E.subtype e)
  exact core E x u s t a b F ⟨hx,ha1,hu,hp,hs,hab,hb,hc,hl,hF0,hF,hder⟩

end SeamAI
