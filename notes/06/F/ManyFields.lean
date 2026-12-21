module

public import F.Original

/-!
# Different coefficient fields for different Fredholm series

A finite subfamily fits in a common number field together with the evaluation
point. Denominators remain admissible, and conjugates in the larger field
are bounded by restricting the embeddings.
-/

@[expose] public section
namespace Fred
open Height Filter Topology

variable {ι : Type} {α : ℂ} {d : ι → ℕ}

private theorem compositum [Finite ι] (ha : IsAlgebraic ℚ α)
    (E : ι → Subfield ℂ) [∀ i, NumberField (E i)] :
    ∃ K : Subfield ℂ, NumberField K ∧ α ∈ K ∧ ∀ i, E i ≤ K := by
  classical
  let A := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let T : ι → IntermediateField ℚ ℂ :=
    fun i => (E i).toIntermediateField (fun q => by
      rw [eq_ratCast]
      rw [← map_ratCast (E i).subtype q]
      exact (q : E i).property)
  let : ∀ i : ι, FiniteDimensional ℚ (T i) :=
    fun i => inferInstanceAs (FiniteDimensional ℚ (E i))
  let L := A ⊔ ⨆ i : ι, T i
  let : FiniteDimensional ℚ L := by unfold L; infer_instance
  let : NumberField L := {}
  refine ⟨L.toSubfield, (show NumberField L from inferInstance), ?_, ?_⟩
  · exact (show A ≤ L from le_sup_left) (IntermediateField.mem_adjoin_simple_self ℚ α)
  · intro i
    exact (show T i ≤ L from le_sup_of_le_right (le_iSup T i))

/-- A number field is fixed only within each series. The point may lie
outside all these fields. The bases are distinct integers at least two. -/
theorem independent_many_fields (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (E : ι → Subfield ℂ) [∀ i, NumberField (E i)] (c : ∀ i, ℕ → E i)
    (hd : ∀ i, 2 ≤ d i) (hi : Function.Injective d)
    (hc0 : ∀ i j, c i j ≠ 0)
    (hc : ∀ i, Tendsto (fun k => Real.log (size (c i k)) / (d i:ℝ)^k) atTop (𝓝 0)) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => ∑' j, (c i j : ℂ) * α ^ ((d i) ^ j)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  obtain ⟨K,hK,haK,hle⟩ := @compositum t α _ ha (fun i : t => E i.val)
    (fun i => inferInstanceAs (NumberField (E i.val)))
  let : NumberField K := hK
  let x : K := ⟨α,haK⟩
  have hx : x ≠ 0 := fun h => ha0 (congrArg K.subtype h)
  let f (i : t) : E i.val →+* K := Subfield.inclusion (hle i)
  let b : t → ℕ → K := fun i j => f i (c i.val j)
  have hb (i : t) (j : ℕ) : b i j ≠ 0 :=
    (map_ne_zero_iff (f i) (f i).injective).mpr (hc0 i.val j)
  have h : AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : t => ∑' j, (b i j : ℂ) * (x:ℂ) ^ ((d i.val) ^ j)) :=
    fredholm_independent (ι := t) (E := K) (α := x) (d := fun i => d i.val) (c := b) hx ha1
      (fun i => hd i.val) (hi.comp Subtype.val_injective) hb
      (fun i => height_embedding (f i) (hd i.val) (c i.val) (hc i.val))
  have heq : (fun i : t => ∑' j, (b i j : ℂ) * (x:ℂ) ^ ((d i.val) ^ j)) =
      (fun i : t => ∑' j, (c i.val j : ℂ) * α ^ ((d i.val) ^ j)) := by
    funext i
    apply tsum_congr
    intro j
    rfl
  rw [heq] at h
  exact h


/-- The quantitative conclusion also tolerates distinct coefficient fields.
The exponent depends on the chosen finite list and the degree bound. -/
theorem fixed_degree_many_fields [Fintype ι]
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (E : ι → Subfield ℂ) [∀ i, NumberField (E i)] (c : ∀ i, ℕ → E i)
    (hd : ∀ i, 2 ≤ d i) (hi : Function.Injective d)
    (hc0 : ∀ i j, c i j ≠ 0)
    (hc : ∀ i, Tendsto (fun k => Real.log (size (c i k)) / (d i:ℝ)^k) atTop (𝓝 0))
    (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : MvPolynomial ι ℤ, P ≠ 0 → P.totalDegree ≤ D →
      Real.exp (-(C * (1 + Real.log (1 + (↑(P.support.sup fun m => (P.coeff m).natAbs) : ℝ))))) ≤
        ‖MvPolynomial.aeval (fun i => ∑' j, (c i j : ℂ) * α ^ ((d i) ^ j)) P‖ := by
  classical
  obtain ⟨K,hK,haK,hle⟩ := compositum ha E
  let : NumberField K := hK
  let x : K := ⟨α,haK⟩
  have hx : x ≠ 0 := fun h => ha0 (congrArg K.subtype h)
  let f (i : ι) : E i →+* K := Subfield.inclusion (hle i)
  let b : ι → ℕ → K := fun i j => f i (c i j)
  have hb (i : ι) (j : ℕ) : b i j ≠ 0 :=
    (map_ne_zero_iff (f i) (f i).injective).mpr (hc0 i j)
  have h := fredholm_fixed_degree (c := b) hx ha1 hd hi hb
    (fun i => height_embedding (f i) (hd i) (c i) (hc i)) D
  have heq : (fun i => value x (d i) (b i)) =
      (fun i => ∑' j, (c i j : ℂ) * α ^ ((d i) ^ j)) := by
    funext i
    apply tsum_congr
    intro j
    rw [Subfield.coe_mul, Seam.val_pow]
    rfl
  rwa [heq] at h

#print axioms independent_many_fields
#print axioms fixed_degree_many_fields

end Fred
