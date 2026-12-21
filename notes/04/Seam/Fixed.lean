module

public import Seam.Controls
public import Seam.Witness
public import Seam.Data
public import Seam.Series
public import Seam.Budget
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Lifts

/-! Descent of a rational fraction to the number field of the putative sum. -/

@[expose] public section

open Filter Topology Polynomial

namespace Seam
noncomputable section

/-- The coefficients, the base and the putative algebraic series value lie in
one number field. Only the nonzero coefficients of each polynomial are needed. -/
theorem fixed_data_field (P Q : Polynomial ℂ)
    (hP : ∀ n, IsAlgebraic ℚ (P.coeff n)) (hQ : ∀ n, IsAlgebraic ℚ (Q.coeff n))
    (α S : ℂ) (ha : IsAlgebraic ℚ α) (hS : IsAlgebraic ℚ S) :
    ∃ E : Subfield ℂ, NumberField E ∧ α ∈ E ∧ S ∈ E ∧
      (∃ p : Polynomial E, p.map E.subtype = P) ∧
      (∃ q : Polynomial E, q.map E.subtype = Q) := by
  let A := insert α (insert S ((P.coeffs : Set ℂ) ∪ (Q.coeffs : Set ℂ)))
  have hA : A.Finite := ((P.coeffs.finite_toSet.union Q.coeffs.finite_toSet).insert S).insert α
  have hint (x : ℂ) (hx : x ∈ A) : IsIntegral ℚ x := by
    rcases hx with rfl|rfl|hx|hx
    · exact ha.isIntegral
    · exact hS.isIntegral
    · obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hx
      exact (hP i).isIntegral
    · obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hx
      exact (hQ i).isIntegral
  let F := IntermediateField.adjoin ℚ A
  let : Finite A := hA
  let : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin hint
  have hF : NumberField F := {}
  have hsub : A ⊆ (F.toSubfield : Set ℂ) := IntermediateField.subset_adjoin ℚ A
  refine ⟨F.toSubfield, hF, hsub (Or.inl rfl), hsub (Or.inr (Or.inl rfl)), ?_, ?_⟩
  · apply (lifts_iff_set_range (f := F.toSubfield.subtype) P).mp
    apply (lifts_iff_coeffs_subset_range _).mpr
    exact fun x hx => ⟨⟨x, hsub (Or.inr (Or.inr (Or.inl hx)))⟩, rfl⟩
  · apply (lifts_iff_set_range (f := F.toSubfield.subtype) Q).mp
    apply (lifts_iff_coeffs_subset_range _).mpr
    exact fun x hx => ⟨⟨x, hsub (Or.inr (Or.inr (Or.inr hx)))⟩, rfl⟩

theorem fixed_ratio_parts (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r) :
    ∃ a b : ℕ, b < a ∧ 2 ≤ b ∧ a.Coprime b ∧ (a : ℝ) / b = r := by
  have hd := r.den_pos
  have hb : 2 ≤ r.den := by
    by_contra h
    have he : r.den = 1 := by omega
    exact hn ⟨r.num, by simpa [he] using r.num_div_den⟩
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr (zero_le_one.trans hr.le)
  have hq : (r.num.natAbs : ℚ) / r.den = r := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hnum, Rat.num_div_den]
  have hab : r.den < r.num.natAbs := by
    rw [← hq, one_lt_div (Nat.cast_pos.mpr hd)] at hr
    exact_mod_cast hr
  exact ⟨r.num.natAbs, r.den, hab, hb, r.reduced, by
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) hq⟩

theorem fixed_impossible (main : Core) {E : Subfield ℂ} [NumberField E]
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    {P Q : Polynomial E} (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 1)
    (hPne : P ≠ 0) {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    (s : E) (hs : (s : ℂ) = ∑' i, ((P.eval (α ^ u i) / Q.eval (α ^ u i) : E) : ℂ)) :
    False := by
  obtain ⟨c, hz, hne, ht⟩ := taylor_bounds hP0 hQ0 hPne ha0 ha1
  let z := fun i => P.eval (α ^ u i) / Q.eval (α ^ u i)
  apply main hab hb hc hu hp hlim ha0 ha1 s z (fun _ => c)
  · refine ⟨fun _ => Set.finite_range_const, ?_, ?_, ?_⟩
    · have hr : 1 < (a : ℝ) / b := by
        rw [one_lt_div (by exact_mod_cast (show 0 < b by omega))]
        exact_mod_cast hab
      exact prefix_budget P Q α s hu hp hr hlim
    · obtain ⟨C, hC⟩ := tail_bound hP0 hQ0 ha0 ha1 hu
      refine ⟨C, fun k => ?_⟩
      change ‖E.subtype (s - ∑ i ∈ Finset.range k, z i)‖ ≤ _
      rw [map_sub, map_sum, Subfield.subtype_apply, hs]
      exact hC k
    · intro d
      obtain ⟨C, hC⟩ := ht d
      exact ⟨C, hu.tendsto_atTop.eventually hC⟩
  · exact fixed_witness hab hb hc hu hp hlim ha0 ha1 c hz hne

/-- A single fixed rational function with algebraic coefficients. -/
theorem fixed_of_core (main : Core) : Statement := by
  intro P Q hP hQ hP0 hQ0 hPne α ha ha0 ha1 u hu hp r hr hn hlim _hden hsum
  let S := ∑' i, P.eval (α ^ u i) / Q.eval (α ^ u i)
  obtain ⟨E, hE, hα, hS, ⟨p, hpP⟩, ⟨q, hqQ⟩⟩ := fixed_data_field P Q hP hQ α S ha hsum
  let x : E := ⟨α, hα⟩
  let s : E := ⟨S, hS⟩
  have hx : x ≠ 0 := fun e => ha0 (congrArg E.subtype e)
  have hpz : p.eval 0 = 0 := by
    apply E.subtype.injective
    rw [map_zero, ← eval_zero_map, hpP, hP0]
  have hqz : q.eval 0 = 1 := by
    apply E.subtype.injective
    rw [map_one, ← eval_zero_map, hqQ, hQ0]
  have hpne : p ≠ 0 := by
    intro h
    exact hPne (hpP.symm.trans (by rw [h, Polynomial.map_zero]))
  obtain ⟨a,b,hab,hb,hc,heq⟩ := fixed_ratio_parts r hr hn
  have hlim' : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)) := by
    rwa [heq]
  apply fixed_impossible main hab hb hc hu hp hlim' hpz hqz hpne hx ha1 s
  change S = ∑' i, E.subtype (p.eval (x ^ u i) / q.eval (x ^ u i))
  unfold S
  apply tsum_congr
  intro i
  rw [map_div₀, ← eval_map_apply, ← eval_map_apply, hpP, hqQ, map_pow]
  rfl

end
end Seam
