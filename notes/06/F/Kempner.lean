module
public import F.ExampleResult

@[expose] public section

/-! Corollary for the classical Kempner number and arbitrary integer shifts
from zero up to the square of the index in all other bases. -/
namespace Fred
open Filter Topology Height

noncomputable def kempner : ℂ := ∑' h : ℕ, (1 : ℂ) / 2 ^ (2 ^ h : ℕ)

theorem kempner_mixed (w : ℕ → ℕ → ℕ) (hw : ∀ d h, w d h ≤ h ^ 2) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun d : {d : ℕ // 2 ≤ d} =>
        if d.val = 2 then kempner
        else ∑' h : ℕ, (2:ℂ) ^ (w d.val h) / 2 ^ (d.val ^ h)) := by
  have ha : IsAlgebraic ℚ ((1:ℂ)/2) :=
    by simpa using (isAlgebraic_algebraMap (A := ℂ) ((1:ℚ)/2))
  let A := IntermediateField.adjoin ℚ ({(1:ℂ)/2} : Set ℂ)
  let : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let E := A.toSubfield
  let : NumberField E := (show NumberField A from {})
  let x : E := ⟨(1:ℂ)/2,IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hx : x ≠ 0 := fun h => (by norm_num : (1:ℂ)/2 ≠ 0) (congrArg E.subtype h)
  have hx1 : ‖(x:ℂ)‖ < 1 := by change ‖(1:ℂ)/2‖ < 1; norm_num
  let v := fun (d : ℕ) (h : ℕ) => if d = 2 then 0 else w d h
  have hheight (d : {d : ℕ // 2 ≤ d}) :
      Tendsto (fun h : ℕ => logHeight₁ ((2:E) ^ v d.val h) / (d.val:ℝ)^h) atTop (𝓝 0) := by
    apply squeeze_zero _ _ (square_height E d.property)
    · intro h
      exact div_nonneg (zero_le_logHeight₁ _) (by positivity)
    · intro h
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [logHeight₁_pow,logHeight₁_pow]
      apply mul_le_mul_of_nonneg_right _ (zero_le_logHeight₁ _)
      have hv : v d.val h ≤ h ^ 2 := by unfold v; split; exact Nat.zero_le _; exact hw _ _
      exact_mod_cast hv
  have hm := nishioka hx hx1 (fun d h => (2 : E) ^ v d.val h)
    (fun d h => pow_ne_zero _ (by norm_num)) hheight
  have heq : (fun d : {d : ℕ // 2 ≤ d} =>
      ∑' h : ℕ, ((↑((2:E) ^ v d.val h)) : ℂ) * (x:ℂ) ^ (d.val ^ h)) =
      (fun d : {d : ℕ // 2 ≤ d} =>
        if d.val = 2 then kempner
        else ∑' h : ℕ, (2:ℂ) ^ (w d.val h) / 2 ^ (d.val ^ h)) := by
    funext d
    have htwo : ((2:E) : ℂ) = 2 := map_ofNat E.subtype 2
    by_cases he : d.val = 2
    · simp only [ite_eq_left he, kempner]
      apply tsum_congr
      intro h
      simp [v, he, x, div_eq_mul_inv]
    · simp only [ite_eq_right he]
      apply tsum_congr
      intro h
      simp [v, he, x, htwo, div_eq_mul_inv]
  rw [← heq]
  exact hm

theorem kempner_square :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun d : {d : ℕ // 2 ≤ d} =>
        if d.val = 2 then kempner
        else ∑' h : ℕ, (2:ℂ) ^ (h^2) / 2 ^ (d.val ^ h)) :=
  kempner_mixed (fun _ h => h^2) (fun _ _ => le_rfl)

#print axioms kempner_mixed
#print axioms kempner_square
end Fred
