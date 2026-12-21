module

public import Seam.ControlsBinary
public import Seam.Data
public import Seam.Budget
public import Seam.Series
public import Seam.Witness
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Moving signs. No regularity or periodicity of the signs is required. -/

@[expose] public section

open Filter Topology IntermediateField

namespace Seam

private theorem sign_field (α S : ℂ) (ha : IsAlgebraic ℚ α) (hs : IsAlgebraic ℚ S) :
    ∃ E : Subfield ℂ, NumberField E ∧ α ∈ E ∧ S ∈ E := by
  let F := IntermediateField.adjoin ℚ ({α,S} : Set ℂ)
  have : FiniteDimensional ℚ F := finiteDimensional_adjoin_pair ha.isIntegral hs.isIntegral
  have hF : NumberField F := {}
  exact ⟨F.toSubfield, hF, mem_adjoin_pair_left ℚ α S, mem_adjoin_pair_right ℚ α S⟩

private theorem sign_data {E : Subfield ℂ} [NumberField E] {α : E} (ha0 : α ≠ 0)
    (ha1 : ‖(α : ℂ)‖ < 1)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    (s : ℕ → E) (hs : ∀ k, s k = 1 ∨ s k = -1) (S : E)
    (hS : (S : ℂ) = ∑' k, ((α ^ u k / (1 - s k * (α ^ u k)^2) : E) : ℂ)) :
    ∃ c : ℕ → ℕ → E, (∀ k, c k 1 = 1) ∧
      Bounds α S u (fun k => α ^ u k / (1 - s k * (α ^ u k)^2)) c := by
  obtain ⟨c,_,hc1,hcf,hct⟩ := sign_taylor ha0 ha1 s hs
  refine ⟨c,hc1,hcf,prefix_budget_sign α S s hs hmono hu hr hlim,?_,?_⟩
  · obtain ⟨C,hC⟩ := sign_tail ha0 ha1 hmono s hs
    refine ⟨C, fun k => ?_⟩
    rw [part, Subfield.coe_sub, hS]
    rw [show (↑(∑ i ∈ Finset.range k, α ^ u i / (1 - s i * (α ^ u i)^2) : E) : ℂ) =
        ∑ i ∈ Finset.range k, ((α ^ u i / (1 - s i * (α ^ u i)^2) : E) : ℂ)
      from map_sum E.subtype _ _]
    exact hC k
  · intro d
    obtain ⟨C,hC⟩ := hct d
    exact ⟨C, (hmono.tendsto_atTop.eventually hC).mono fun k hk => hk k⟩

private theorem sign_ratio {r : ℚ} (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r) :
    ∃ a b : ℕ, b < a ∧ 2 ≤ b ∧ a.Coprime b ∧ (r : ℝ) = (a : ℝ)/b := by
  have hd := r.den_pos
  have hb : 2 ≤ r.den := by
    by_contra h
    have he : r.den = 1 := by omega
    exact hn ⟨r.num, by simpa [he] using r.num_div_den⟩
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr (zero_le_one.trans hr.le)
  have hq : (r.num.natAbs : ℚ) / r.den = r := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hnum, r.num_div_den]
  refine ⟨r.num.natAbs, r.den, ?_, hb, r.reduced, ?_⟩
  · rw [← hq, one_lt_div (Nat.cast_pos.mpr hd)] at hr
    exact_mod_cast hr
  · simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) hq.symm

/-- The common transcendence argument gives the moving-sign kernel,
including signs determined by the parity of the running index. -/
theorem controls_sign_of_core (main : Core) : SignStatement := by
  intro α hα hα0 hα1 u hmono hu r hr hn hlim σ hσ hsum
  let y := ∑' k, α ^ u k / (1 - σ k * (α ^ u k)^2)
  obtain ⟨E,hE,haE,hyE⟩ := sign_field α y hα hsum
  let _ : NumberField E := hE
  let α' : E := ⟨α,haE⟩
  let S : E := ⟨y,hyE⟩
  have hmem (k : ℕ) : σ k ∈ E := by
    rcases hσ k with h|h
    · rw [h]
      exact E.one_mem
    · rw [h]
      exact E.neg_mem E.one_mem
  let s (k : ℕ) : E := ⟨σ k,hmem k⟩
  have hs (k : ℕ) : s k = 1 ∨ s k = -1 := by
    rcases hσ k with h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have ha0 : α' ≠ 0 := fun h => hα0 (congrArg (fun x : E => (x : ℂ)) h)
  have ha1 : ‖(α' : ℂ)‖ < 1 := hα1
  have hS : (S : ℂ) = ∑' k, ((α' ^ u k / (1 - s k * (α' ^ u k)^2) : E) : ℂ) := by
    simp only [Subfield.coe_div, SubmonoidClass.coe_pow, Subfield.coe_sub, Subfield.coe_one,
      Subfield.coe_mul]
    rfl
  obtain ⟨c,hone,hbounds⟩ := sign_data ha0 ha1 u hmono hu (by exact_mod_cast hr :
    (1:ℝ) < r) hlim s hs S hS
  obtain ⟨a,b,hab,hb,hc,hq⟩ := sign_ratio hr hn
  rw [hq] at hlim
  exact main hab hb hc hmono hu hlim ha0 ha1 S _ c hbounds
    (sign_witness hab hb hc hmono hu hlim ha0 ha1 c hone)

end Seam
