module

public import PolySeam.Words
public import PolySeam.Rigid

@[expose] public section

/-! # Selecting rigid words from streams with two-term growth -/

namespace PolySeam
open Filter Topology

variable {ι : Type} [Fintype ι] {b : ℕ}

private theorem finite_between_tails {P : ι × ℤ → Prop}
    (hlo : ∀ i, ∀ᶠ k in atBot, ¬ P (i,k))
    (hhi : ∀ i, ∀ᶠ k in atTop, ¬ P (i,k)) : {x | P x}.Finite := by
  choose l hl using fun i => eventually_atBot.mp (hlo i)
  choose u hu using fun i => eventually_atTop.mp (hhi i)
  apply (Set.finite_iUnion
    (fun i => (Set.finite_Icc (l i) (u i)).image (Prod.mk i))).subset
  rintro ⟨i,k⟩ hk
  exact Set.mem_iUnion.mpr ⟨i, k, ⟨le_of_not_ge (fun h => hl i k h hk),
    le_of_not_ge (fun h => hu i k h hk)⟩, rfl⟩

/-- Weights bounded from above and away from zero use finitely many labels. -/
theorem weight_locally_finite (S : ι → Stream b) (a c : ℝ) (ha : 0 < a) :
    {x | a ≤ weight S x ∧ weight S x ≤ c}.Finite := by
  apply finite_between_tails
  · intro i
    filter_upwards [(S i).small.eventually_lt_const ha] with k hk
    exact fun h => hk.not_ge h.1
  · intro i
    filter_upwards [(S i).large.eventually (eventually_gt_atTop c)] with k hk
    exact fun h => hk.not_ge h.2

/-- The second coordinate tends to zero uniformly as the weight tends to zero. -/
theorem correction_small (S : ι → Stream b) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, weight S x < δ → |correction S x| < ε := by
  classical
  let E := {x | ε ≤ |correction S x| ∧ weight S x ≤ 1}
  have he : E.Finite := by
    apply finite_between_tails
    · intro i
      filter_upwards [(S i).small₂.abs.eventually_lt_const (show |(0 : ℝ)| < ε by
        simpa using hε)] with k hk
      exact fun h => hk.not_ge h.1
    · intro i
      filter_upwards [(S i).large.eventually (eventually_gt_atTop 1)] with k hk
      exact fun h => hk.not_ge h.2
  by_cases h : E.Nonempty
  · obtain ⟨y, hy, hmin⟩ :=
      he.toFinset.exists_min_image (weight S) (he.toFinset_nonempty.mpr h)
    refine ⟨weight S y, (S y.1).pos y.2, ?_⟩
    intro x hx
    by_contra! hbad
    exact hx.not_ge (hmin x (he.mem_toFinset.mpr
      ⟨hbad, hx.le.trans (he.mem_toFinset.mp hy).2⟩))
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    exact lt_of_not_ge (fun hbad => h ⟨x, hbad, hx.le⟩)

/-- Every finite word in the variables admits a choice of displacements
that isolates it up to permutation, using the two asymptotic coefficients. -/
theorem select_rigid (S : ι → Stream b)
    (hinj : Function.Injective (fun x => (weight S x, correction S x))) (t : List ι) :
    ∃ s : List (ι × ℤ), s.map Prod.fst = t ∧ Rigid (weight S) (correction S) s :=
  exists_rigid (fun x => (S x.1).pos x.2) (weight_locally_finite S) (correction_small S)
    (fun i _ hε => ((S i).small.eventually_lt_const hε).exists) hinj t

end PolySeam
