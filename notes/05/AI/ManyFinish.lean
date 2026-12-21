module

public import AI.ManyData
public import Star.Masks

/-! Reducing independence of all moments to exact data over a number field. -/

@[expose] public section
open Filter Topology MvPolynomial
namespace SeamAI

private theorem all_degree_drop {H : MvPolynomial ℕ ℚ} {i : ℕ}
    (hne : pderiv i H ≠ 0) : (pderiv i H).totalDegree < H.totalDegree := by
  have hpos : 0 < H.totalDegree := by
    by_contra! h
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h), pderiv_C] at hne
    exact hne rfl
  apply (Finset.sup_lt_iff hpos).mpr
  intro m hm
  have hn := mem_support_iff.mp hm
  rw [coeff_pderiv] at hn
  have hm' := mem_support_iff.mpr (left_ne_zero_of_mul hn)
  have h := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h
  exact h

/-- Restrict a polynomial relation of minimal total degree to its active variables.
Every first partial derivative with respect to these variables has nonzero value. -/
theorem active_relation {v : ℕ → ℂ} (h : ¬ AlgebraicIndependent ℚ v) :
    ∃ t : Finset ℕ, t.Nonempty ∧ ∃ F : MvPolynomial (↥t) ℚ, F ≠ 0 ∧
      aeval (fun i : t => v i.val) F = 0 ∧
      ∀ i : t, aeval (fun j : t => v j.val) (pderiv i F) ≠ 0 := by
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  have hm : ∃ n : ℕ, ∃ H : MvPolynomial ℕ ℚ, H ≠ 0 ∧
      aeval v H = 0 ∧ H.totalDegree = n := by
    obtain ⟨F,hF,hF'⟩ := h
    exact ⟨_,F,hF',hF,rfl⟩
  obtain ⟨H,hH,he,hmin⟩ := Nat.find_spec hm
  have hnv : H.vars.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hem
    have hc := vars_eq_empty_iff_eq_C.mp hem
    rw [hc,aeval_C] at he
    have h0 : H.coeff 0 = 0 := (algebraMap ℚ ℂ).injective (by rw [he,map_zero])
    exact hH (hc.trans (by rw [h0,map_zero]))
  have hd (i : ℕ) (hi : i ∈ H.vars) : aeval v (pderiv i H) ≠ 0 := by
    have hn : pderiv i H ≠ 0 := by
      intro hz
      obtain ⟨m,hm',hmi⟩ := (mem_vars_iff_mem_support i).mp hi
      have h := coeff_pderiv (i := i) H (m - Finsupp.single i 1)
      rw [hz,Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hmi)] at h
      change (0:ℚ) = _ at h
      exact (mul_ne_zero (mem_support_iff.mp hm') (by positivity)) h.symm
    have hlt := all_degree_drop hn
    rw [hmin] at hlt
    exact fun hz => Nat.find_min hm hlt ⟨_,hn,hz,rfl⟩
  obtain ⟨F,hF⟩ := exists_rename_coe_vars_eq H
  let s : H.vars → ℕ := Subtype.val
  have hs : Function.Injective s := Subtype.val_injective
  have hren : rename s F = H := hF
  refine ⟨H.vars,hnv,F,fun hz => hH (hren.symm.trans (by rw [hz,map_zero])),?_,?_⟩
  · exact (aeval_rename s v F).symm.trans (by rw [hren,he])
  · intro i
    have h := hd (s i) i.property
    rw [← hren,pderiv_rename hs,aeval_rename] at h
    exact h

theorem all_of_core (core : ManyCore) {α : ℂ} {u : ℕ → ℕ}
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (moment α u) := by
  rw [← Algebra.IsAlgebraic.algebraicIndependent_iff ℚ _]
  by_contra h
  obtain ⟨t,ht,F,hF0,hF,hder⟩ := active_relation h
  let : Nonempty (↥t) := Finset.nonempty_coe_sort.mpr ht
  obtain ⟨a,b,hab,hb,hc,heq⟩ := Seam.fixed_ratio_parts r hr hn
  rw [← heq] at hl
  let A := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let E := A.toSubfield
  let : NumberField E := (show NumberField A from {})
  let x : E := ⟨α,IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hx : x ≠ 0 := fun e => ha0 (congrArg E.subtype e)
  exact core (↥t) E x u Subtype.val a b F
    ⟨hx,ha1,hu,hp,Subtype.val_injective,hab,hb,hc,hl,hF0,hF,hder⟩

end SeamAI
