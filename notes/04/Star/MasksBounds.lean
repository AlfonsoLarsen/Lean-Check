module

public import Seam.Main

/-! Common-field descent and uniform bounds for a finite menu of fractions. -/

@[expose] public section
open Height Filter Topology Polynomial
namespace SeamStar

noncomputable section
open Seam

variable {ι : Type*} [Finite ι]

/-- One and the same number field handles every possible selector. -/
theorem mask_field (P Q : ι → Polynomial ℂ)
    (hP : ∀ i n, IsAlgebraic ℚ ((P i).coeff n))
    (hQ : ∀ i n, IsAlgebraic ℚ ((Q i).coeff n))
    (α S : ℂ) (ha : IsAlgebraic ℚ α) (hS : IsAlgebraic ℚ S) :
    ∃ E : Subfield ℂ, NumberField E ∧ α ∈ E ∧ S ∈ E ∧
      (∃ p : ι → Polynomial E, ∀ i, (p i).map E.subtype = P i) ∧
      (∃ q : ι → Polynomial E, ∀ i, (q i).map E.subtype = Q i) := by
  classical
  let A := insert α (insert S (⋃ i, ((P i).coeffs : Set ℂ) ∪ ((Q i).coeffs : Set ℂ)))
  have hA : A.Finite :=
    ((Set.finite_iUnion (fun i => (P i).coeffs.finite_toSet.union
      (Q i).coeffs.finite_toSet)).insert S).insert α
  have hint (x : ℂ) (hx : x ∈ A) : IsIntegral ℚ x := by
    rcases hx with rfl|rfl|hx
    · exact ha.isIntegral
    · exact hS.isIntegral
    obtain ⟨i,hx|hx⟩ := Set.mem_iUnion.mp hx
    · obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.mp hx
      exact (hP i n).isIntegral
    · obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.mp hx
      exact (hQ i n).isIntegral
  let F := IntermediateField.adjoin ℚ A
  let : Finite A := hA
  let : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin hint
  have hF : NumberField F := {}
  have hsub : A ⊆ (F.toSubfield : Set ℂ) := IntermediateField.subset_adjoin ℚ A
  refine ⟨F.toSubfield, hF, hsub (Or.inl rfl), hsub (Or.inr (Or.inl rfl)), ?_, ?_⟩
  · refine (Classical.skolem (p := fun i : ι => fun r : Polynomial F.toSubfield => r.map F.toSubfield.subtype = P i)).mp ?_
    intro i
    apply (lifts_iff_set_range (f := F.toSubfield.subtype) (P i)).mp
    apply (lifts_iff_coeffs_subset_range _).mpr
    exact fun x hx => ⟨⟨x, hsub (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl hx⟩)))⟩, rfl⟩
  · refine (Classical.skolem (p := fun i : ι => fun r : Polynomial F.toSubfield => r.map F.toSubfield.subtype = Q i)).mp ?_
    intro i
    apply (lifts_iff_set_range (f := F.toSubfield.subtype) (Q i)).mp
    apply (lifts_iff_coeffs_subset_range _).mpr
    exact fun x hx => ⟨⟨x, hsub (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inr hx⟩)))⟩, rfl⟩

variable {E : Subfield ℂ} {α : E} {u : ℕ → ℕ}

theorem mask_term {P Q : ι → Polynomial E}
    (hP0 : ∀ i, (P i).eval 0 = 0) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (ha1 : ‖(α : ℂ)‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (n : ℕ),
      ‖(((P i).eval (α ^ n) / (Q i).eval (α ^ n) : E) : ℂ)‖ ≤ C * ‖(α : ℂ)‖ ^ n := by
  choose T _ hT using fun i => series_term_bound (hP0 i) (hQ0 i) ha1
  obtain ⟨C,hC⟩ := (Set.finite_range T).bddAbove
  refine ⟨max C 0, le_max_right .., fun i n => (hT i n).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self i)).trans (le_max_left ..))
    (pow_nonneg (norm_nonneg _) _)

theorem mask_taylor (P : ι → Polynomial E) {Q : ι → Polynomial E}
    (hQ0 : ∀ i, (Q i).eval 0 = 1) (ha1 : ‖(α : ℂ)‖ < 1) (d : ℕ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ i : ι,
      ‖(((P i).eval (α ^ n) / (Q i).eval (α ^ n) -
        ∑ j ∈ Finset.range d, seriesCoeff (P i) (Q i) j * α ^ (j * n) : E) : ℂ)‖ ≤
          C * ‖(α : ℂ)‖ ^ (d * n) := by
  choose T hT using fun i => seriesCoeff_bound (P i) (hQ0 i) ha1 d
  obtain ⟨C,hC⟩ := (Set.finite_range T).bddAbove
  refine ⟨C, Filter.eventually_all.mpr fun i => (hT i).mono fun n hn => hn.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hC (Set.mem_range_self i)) (pow_nonneg (norm_nonneg _) _)

variable [NumberField E]

theorem mask_poly_budget (P : Polynomial E) (α : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      logHeight₁ (P.eval (α ^ n)) ≤ C * (n : ℝ) := by
  let R := Finset.range (P.natDegree + 1)
  let B := fun i : ℕ => logHeight₁ (P.coeff i) + (i : ℝ) * logHeight₁ α
  let T := (totalWeight E : ℝ) * Real.log R.card
  have ht : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hb : 0 ≤ ∑ i ∈ R, B i := Finset.sum_nonneg fun i _ =>
    add_nonneg (zero_le_logHeight₁ _) (mul_nonneg (Nat.cast_nonneg _) (zero_le_logHeight₁ _))
  refine ⟨T + ∑ i ∈ R, B i, add_nonneg ht hb, fun n hn => ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Polynomial.eval_eq_sum_range, add_mul, Finset.sum_mul]
  refine (logHeight₁_sum_le R (fun i => P.coeff i * (α ^ n) ^ i)).trans
    (add_le_add (le_mul_of_one_le_right ht h1) (Finset.sum_le_sum fun i _ => ?_))
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_pow, logHeight₁_pow]
  dsimp [B]
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (zero_le_logHeight₁ _) h1) (by ring_nf; exact le_rfl)

theorem mask_height (P Q : ι → Polynomial E) (α : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (n : ℕ), 0 < n →
      logHeight₁ ((P i).eval (α ^ n) / (Q i).eval (α ^ n)) ≤ C * (n : ℝ) := by
  choose T _ hT using fun i => mask_poly_budget (P i) α
  choose U _ hU using fun i => mask_poly_budget (Q i) α
  obtain ⟨C,hC⟩ := (Set.finite_range fun i => T i + U i).bddAbove
  refine ⟨max C 0, le_max_right .., fun i n hn => ?_⟩
  rw [div_eq_mul_inv]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  refine (add_le_add (hT i n hn) (hU i n hn)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self i)).trans (le_max_left ..))
    (Nat.cast_nonneg _)

theorem mask_bounds {P Q : ι → Polynomial E}
    (hP0 : ∀ i, (P i).eval 0 = 0) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (ha1 : ‖(α : ℂ)‖ < 1)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    (σ : ℕ → ι) (s : E)
    (hs : (s : ℂ) = ∑' k, (((P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k) : E) : ℂ)) :
    Bounds α s u (fun k => (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k))
      (fun k => seriesCoeff (P (σ k)) (Q (σ k))) := by
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · apply (Set.finite_range (fun i => seriesCoeff (P i) (Q i) j)).subset
    rintro _ ⟨k,rfl⟩
    exact ⟨σ k,rfl⟩
  · obtain ⟨T,ht,hT⟩ := mask_height P Q α
    exact prefix_budget_of_bound s _ ht (fun k => hT (σ k) (u k) (hp k)) hu hp hr hlim
  · obtain ⟨C,hc,hC⟩ := mask_term hP0 hQ0 ha1
    obtain ⟨B,hB⟩ := geometric_tail_bound (norm_nonneg _) ha1 hu
      (fun k => (((P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k) : E) : ℂ))
      hc (fun k => hC (σ k) (u k))
    refine ⟨B, fun k => ?_⟩
    let z := fun i => (P (σ i)).eval (α ^ u i) / (Q (σ i)).eval (α ^ u i)
    change ‖E.subtype (s - ∑ i ∈ Finset.range k, z i)‖ ≤ _
    rw [map_sub, map_sum, Subfield.subtype_apply, hs]
    exact hB k
  · intro d
    obtain ⟨C,hC⟩ := mask_taylor P hQ0 ha1 d
    exact ⟨C, (hu.tendsto_atTop.eventually hC).mono fun k hk => hk (σ k)⟩

end
end SeamStar
