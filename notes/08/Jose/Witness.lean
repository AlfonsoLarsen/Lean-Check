module
public import Jose.Iteration
public import Jose.Chain

@[expose] public section

/-! Uniform isolation for a nonzero coefficient of a substituted polynomial.
The witness is valid simultaneously for all finite truncations containing it. -/
noncomputable section
namespace Jose
open Filter MvPolynomial
variable {ι σ : Type} [Fintype σ] [DecidableEq ι]

def Directions (A : ι × ℕ → σ → ℤ) (M : ℕ) : Prop :=
  ∀ P : MvPolynomial σ ℤ, 0 < P.totalDegree →
    ∃ i : ι, ∀ s : Finset ℕ, M ≤ s.card → ∃ k ∈ s,
      (direction A (i,k) P).totalDegree + 1 = P.totalDegree ∧
      direction A (i,k) P ≠ 0

private def Track (A : ι × ℕ → σ → ℤ) (b : σ → ℤ) (P : MvPolynomial σ ℤ)
    (d : ℕ) (w : Multiset (ι × ℕ)) : Prop :=
  ∃ R : MvPolynomial σ ℤ, R ≠ 0 ∧ R.totalDegree + d = P.totalDegree ∧
  ∀ S : Finset (ι × ℕ), w.toFinset ⊆ S → ∀ t,
    (subPoly A b S R).coeff t ≠ 0 →
    (subPoly A b S P).coeff (t + w.toFinsupp) ≠ 0

private theorem step_track (A : ι × ℕ → σ → ℤ) (b : σ → ℤ) (M : ℕ)
    (h : Directions A M) (P : MvPolynomial σ ℤ) (d : ℕ) (hd : d < P.totalDegree)
    (w : Multiset (ι × ℕ)) (hw : Track A b P d w) :
    ∃ i : ι, ∀ s : Finset ℕ, M ≤ s.card → ∃ k ∈ s, Track A b P (d+1) ((i,k) ::ₘ w) := by
  obtain ⟨R, -, hdeg, htr⟩ := hw
  obtain ⟨i, hi⟩ := h R (by omega)
  refine ⟨i, fun s hs => ?_⟩
  obtain ⟨k, hk, hD, hn⟩ := hi s hs
  refine ⟨k, hk, direction A (i,k) R, hn, by omega, ?_⟩
  intro S hS t ht
  rw [Multiset.toFinset_cons, Finset.insert_subset_iff] at hS
  rw [chain_sub A b S R (i,k) hS.1, coeff_pderiv] at ht
  have hr := htr S hS.2 (t + Finsupp.single (i,k) 1) (left_ne_zero_of_mul ht)
  have hw' : (i,k) ::ₘ w = {(i,k)} + w := rfl
  rw [hw', Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, ← add_assoc]
  exact hr

variable [Fintype ι]

theorem degree_witness (a : ι → ℕ → ℕ) (A : ι × ℕ → σ → ℤ) (b : σ → ℤ)
    (hs : Sparse a) (hr : Rich a) (M : ℕ) (h : Directions A M) (D : ℕ) :
    ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ P : MvPolynomial σ ℤ, P.totalDegree = D → P ≠ 0 →
      ∃ w : Multiset (ι × ℕ), w.card = P.totalDegree ∧ wt a w ≤ K*N ∧ Protected a N w ∧
        ∀ S : Finset (ι × ℕ), w.toFinset ⊆ S → (subPoly A b S P).coeff w.toFinsupp ≠ 0 := by
  obtain ⟨K, hK⟩ := iterate_marks a hs hr M D
  refine ⟨K, ?_⟩
  filter_upwards [hK] with N hN
  intro P hD hn
  subst D
  have h0 : Track A b P 0 0 := by
    refine ⟨P, hn, by simp, ?_⟩
    intro S _ t ht
    simpa using ht
  obtain ⟨w, hw, hwt, hp, R, hR, hdeg, htr⟩ :=
    hN (Track A b P) h0 (step_track A b M h P)
  refine ⟨w, hw, hwt, hp, ?_⟩
  intro S hS
  have hconst := totalDegree_eq_zero_iff_eq_C.mp (show R.totalDegree = 0 by omega)
  have hco : R.coeff 0 ≠ 0 := by
    intro hzero
    exact hR (hconst.trans (by rw [hzero, map_zero]))
  have hc : (subPoly A b S R).coeff 0 ≠ 0 := by
    conv_lhs => rw [hconst]
    simp only [subPoly, aeval_C, MvPolynomial.algebraMap_eq, coeff_C, ite_true]
    exact hco
  simpa using htr S hS 0 hc

theorem uniform_witness (a : ι → ℕ → ℕ) (A : ι × ℕ → σ → ℤ) (b : σ → ℤ)
    (hs : Sparse a) (hr : Rich a) (M : ℕ) (h : Directions A M) (F : Finset (σ →₀ ℕ)) :
    ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ P : MvPolynomial σ ℤ, P.support ⊆ F → P ≠ 0 →
      ∃ w : Multiset (ι × ℕ), w.card = P.totalDegree ∧ wt a w ≤ K*N ∧ Protected a N w ∧
        ∀ S : Finset (ι × ℕ), w.toFinset ⊆ S → (subPoly A b S P).coeff w.toFinsupp ≠ 0 := by
  let D := F.sup fun t => t.toMultiset.card
  choose C hC using degree_witness a A b hs hr M h
  obtain ⟨K, hK⟩ := Finite.exists_le (fun i : Fin (D+1) => C i)
  refine ⟨K, ?_⟩
  filter_upwards [Filter.eventually_all.mpr (fun i : Fin (D+1) => hC i)] with N hN
  intro P hPF hP
  have hle : P.totalDegree ≤ D := by
    rw [totalDegree_eq]
    exact Finset.sup_mono hPF
  let i : Fin (D+1) := ⟨P.totalDegree, by omega⟩
  obtain ⟨w, hw, hwt, hp, he⟩ := hN i P rfl hP
  exact ⟨w,hw,hwt.trans (Nat.mul_le_mul_right N (hK i)),hp,he⟩

end Jose
