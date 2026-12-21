module
public import Rows.Mono
public import Rows.Minimal

/-! Minimal support at a fixed precision, after dividing by one monomial. -/
@[expose] public section
open Filter Topology Kepler.Moving Seam SeamAI
namespace RowAI
noncomputable section

variable {σ : Type} [Fintype σ]

private lemma reduce_scaled_sum {K : Type} [Field K] {S : Subring K} {x : K}
    {n : ℕ} {f : σ → K} (hf : ∀ i, Scaled S x n (f i)) :
    Scaled S x n (∑ i, f i) := by
  unfold Scaled at hf
  choose v hv he using hf
  refine ⟨∑ i, v i, S.sum_mem (fun i _ => hv i), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => he i)

variable {ι : Type} [Fintype ι] {E : Subfield ℂ} [NumberField E]
  {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}

/-- A nonzero relation of every order needs at least two monomials. After
normalization, any relation on a smaller support at a sufficiently late cut
would already persist at the precision detecting minimal support. -/
theorem row_minimal (R : Ratio) (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i) (p : σ → ι →₀ ℕ)
    (hrel : ∃ c : σ → subK g E, c ≠ 0 ∧ ∀ n : ℕ, ∀ᶠ j in atTop,
      Scaled (S g E) (scale U α u 1) n
        (∑ i, (c i : H U E) * rowMono U α u s (p i) j)) :
    ∃ (b : σ → subK g E) (μ ν : σ) (N : ℕ),
      b μ ≠ 0 ∧ b ν ≠ 0 ∧ ν ≠ μ ∧
      (∀ n : ℕ, ∀ᶠ j in atTop, Scaled (S g E) (scale U α u 1) n
        (∑ i, (b i : H U E) * rowMono U α u s (p i) j)) ∧
      ∀ L : ℕ, (N:ℝ) < ((R.p:ℝ)/R.q)^L →
        ∀ d : σ → subK g E, d ≠ 0 → Function.support d ⊂ Function.support b →
          ¬ Scaled (S g E) (scale U α u 1) N
            (∑ i, (d i : H U E) * (rowMono U α u s (p i) L /
              rowMono U α u s (p μ) L)) := by
  classical
  have hBS : (subK g E).toSubring ≤ S g E := R_le_S g
  obtain ⟨b,hb,he,N,hN⟩ := minimal_relation (subK g E) (S g E) (scale U α u 1)
    hBS (scale_S g ha1 1) (fun j i => rowMono U α u s (p i) j) hrel
  obtain ⟨μ,hμ⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    apply hb
    funext i
    change b i = 0
    exact not_not.mp (fun hi => h ⟨i,hi⟩)
  obtain ⟨ν,hν,hne⟩ : ∃ i, b i ≠ 0 ∧ i ≠ μ := by
    by_contra h
    have hz (i : σ) (hi : i ≠ μ) : b i = 0 := by
      by_contra hbi
      exact h ⟨i,hbi,hi⟩
    obtain ⟨j,hj⟩ := (he 1).exists
    rw [Finset.sum_eq_single_of_mem μ (Finset.mem_univ μ)] at hj
    · obtain ⟨_,hm,hi⟩ := rowMono_unit g ha1 hp s hs (p μ) j
      have hbμ : (b μ : H U E) ≠ 0 := fun h0 => hμ (Subtype.ext h0)
      have hv : ((b μ : H U E) * rowMono U α u s (p μ) j)⁻¹ ∈ S g E := by
        rw [mul_inv_rev]
        exact (S g E).mul_mem hi (hBS ((subK g E).inv_mem (b μ).property))
      have h1 := scNeg (scMul hj hv)
      rw [mul_inv_cancel₀ (mul_ne_zero hbμ hm)] at h1
      obtain ⟨v,hv',hvx⟩ := h1
      rw [pow_one] at hvx
      exact scale_tiny g ha ha1 Nat.zero_lt_one v hv' hvx.symm
    · intro i _ hi
      rw [hz i hi, Subfield.coe_zero, zero_mul]
  refine ⟨b,μ,ν,N,hμ,hν,hne,he,?_⟩
  intro L hL d hd hsub hcut
  apply hN d hd hsub
  obtain ⟨hm,hm0,_⟩ := rowMono_unit g ha1 hp s hs (p μ) L
  have hbase := scMul hcut hm
  simp only [Finset.sum_mul, mul_assoc, div_mul_cancel₀ _ hm0] at hbase
  filter_upwards [eventually_ge_atTop L] with j hj
  have hw : (N:ℝ) / (↑(1 : ℕ) : ℝ) < ((R.p:ℝ)/R.q)^L := by
    simpa only [Nat.cast_one, div_one] using hL
  have hdiff : Scaled (S g E) (scale U α u 1) N
      ((∑ i, (d i : H U E) * rowMono U α u s (p i) j) -
       (∑ i, (d i : H U E) * rowMono U α u s (p i) L)) := by
    rw [← Finset.sum_sub_distrib]
    apply reduce_scaled_sum
    intro i
    rw [← mul_sub, mul_comm]
    exact scMul (rowMono_close R g ha ha1 hp hl s hs (p i) hj
      Nat.zero_lt_one hw) (hBS (d i).property)
  have hsum := scAdd hdiff hbase
  rw [sub_add_cancel] at hsum
  exact hsum

end
end RowAI
