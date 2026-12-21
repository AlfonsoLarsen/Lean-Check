module
public import F.Main
public import F.House

/-! Statement at the notation and level of generality of p. 315 of
K. Nishioka, Algebraic independence of Fredholm series, Acta Arith. 100
(2001). The evaluation point need not lie in the coefficient field. -/

@[expose] public section
namespace Fred
open Filter Topology Height

theorem height_embedding {K E : Subfield ℂ} [NumberField K] [NumberField E]
    (f : K →+* E) {d : ℕ} (hd : 2 ≤ d) (c : ℕ → K)
    (hs : Tendsto (fun h => Real.log (size (c h)) / (d : ℝ)^h) atTop (𝓝 0)) :
    Tendsto (fun h => logHeight₁ (f (c h)) / (d : ℝ)^h) atTop (𝓝 0) := by
  refine height_limit hd ?_ hs
  intro k
  let x := c k
  obtain ⟨h1,h2⟩ := (size_le_iff x (size x)).mp le_rfl
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)
  have hp := Nat.pos_of_ne_zero hx.natDenominator_ne_zero
  refine ⟨Algebra.natDenominator x,hp,?_,Real.log_le_log (Nat.cast_pos.mpr hp) h1,?_⟩
  · let g : K →ₐ[ℤ] E := { f with commutes' := fun i => map_intCast f i }
    have hint := (Algebra.isIntegral_natDenominator_smul x).map g
    rw [nsmul_eq_mul,map_mul,map_natCast] at hint
    exact hint
  · intro φ
    rw [Real.exp_log (zero_lt_one.trans_le (one_le_size _))]
    exact h2 (φ.comp f)

theorem nishioka_original (K : Subfield ℂ) [NumberField K]
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (σ : {d : ℕ // 2 ≤ d} → ℕ → K) (hnz : ∀ d h, σ d h ≠ 0)
    (hs : ∀ d, Tendsto (fun h => Real.log (size (σ d h)) / (d.val : ℝ)^h)
      atTop (𝓝 0)) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun d : {d : ℕ // 2 ≤ d} => ∑' h, (σ d h : ℂ) * α ^ (d.val ^ h)) := by
  let A := IntermediateField.adjoin K ({α} : Set ℂ)
  have hx : IsAlgebraic K α := ha.extendScalars (algebraMap ℚ K).injective
  let : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let : FiniteDimensional ℚ A := Module.Finite.trans K A
  let E := A.toSubfield
  let : NumberField E := (show NumberField A from {})
  let x : E := ⟨α,IntermediateField.mem_adjoin_simple_self K α⟩
  let f : K →+* E := algebraMap K A
  have hz : x ≠ 0 := fun h => ha0 (congrArg E.subtype h)
  exact nishioka hz ha1 (fun d h => f (σ d h))
    (fun d h => (map_ne_zero_iff f f.injective).mpr (hnz d h))
    (fun d => height_embedding f d.property (σ d) (hs d))

#print axioms nishioka_original
end Fred
