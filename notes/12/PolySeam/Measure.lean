module
public import PolySeam.Force
public import PolySeam.GroupCuts
public import PolySeam.MeasureTransfer
public import PolySeam.Relative
public import PolySeam.Theorem
public import PolySeam.Uniform

@[expose] public section
/-! # A uniform power of the height for bounded total degree

The order of the quantifiers is essential. The exponent is fixed before
the integer coefficients and their height are chosen. -/
noncomputable section
namespace PolySeam
open Filter Topology Finset
variable {ι : Type} [Fintype ι] {b : ℕ}

/-- First hold the set of monomials fixed, allowing their coefficients to vary. -/
theorem stream_measure (S : ι → Stream b) (hb : 1 < b)
    (hinj : Function.Injective (fun x => (weight S x, correction S x)))
    (s : Finset (List ι)) (hs : s.Nonempty)
    (hperm : ∀ t ∈ s, ∀ u ∈ s, t.Perm u → t = u) :
    ∃ K : ℕ, ∀ (p : List ι → ℤ) (H : ℝ), 2 ≤ H →
      (∀ t ∈ s, p t ≠ 0) → (∀ t ∈ s, |(p t : ℝ)| ≤ H) →
      1 < |∑ t ∈ s, (p t : ℝ) * (t.map (fun i => (S i).x)).prod| * H ^ K := by
  classical
  obtain ⟨F, δ, M, q, T, hδ, hF, hq, hmem, hw, hrel⟩ := relative_cluster S hb hinj s hs
  obtain ⟨J,hJ⟩ := group_cuts S hb s hperm F q hF hmem hw
  have hzero : ∀ᶠ n : ℕ in atTop, ∀ p : List ι → ℤ,
      (∀ t ∈ s, |(p t : ℝ)| ≤ (b:ℝ)^margin b δ n) →
      |∑ t ∈ s, (p t : ℝ) * (t.map (fun i => (S i).x)).prod| * (b:ℝ)^(M*(n*b^n)) ≤ 1 →
      ∑ v ∈ F, coeff S p (realize S n v) / (b:ℝ)^target S v n = 0 := by
    filter_upwards [hrel, word_den S hb q, margin_large hb hδ 5, margin_large hb hδ 0,
      uniform_size S hb hδ s q hq, uniform_truncation S hb M s]
      with n hr hd h5 h0 hsize htr
    intro p hp hval
    obtain ⟨hR,hi,hsub,hmid,hsep⟩ := hr
    obtain ⟨D,hD,hDb,hclear⟩ := hd
    have hDb' := hDb.trans (Nat.pow_le_pow_right (zero_lt_one.trans hb) h5)
    rw [pow_zero] at h0
    have hsmall := htr _ _ hR h0 p hp hval
    rw [expansion S] at hsmall
    have hf := force_zero hb hD hDb' h0 _ _ (coeff S p) (cost S) hsub
      (fun v hv => by
        have hl : v.length ≤ q := by simpa only [List.length_map] using hq _ (mem_terms.mp hv).1
        obtain ⟨z,hz⟩ := hclear v hl (mem_terms.mp hv).2
        exact ⟨p (v.map Prod.fst)*z, by rw [coeff,mul_assoc,hz,Int.cast_mul]⟩)
      (hsize p hp) hmid hsep hsmall
    rw [sum_image hi] at hf
    exact hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hJ.and hzero)
  obtain ⟨K,hK⟩ := scale_conversion hb hδ J M N
  refine ⟨K,?_⟩
  intro p H hH hp hsize
  by_contra! hsmall
  obtain ⟨n,hn,hscale⟩ := hK H hH
  obtain ⟨i,hi⟩ := (hN n hn).1 p hp
  apply hi
  refine (hN (n+i.val) (hn.trans (Nat.le_add_right _ _))).2 p
    (fun t ht => (hsize t ht).trans (hscale i).1) ?_
  exact (mul_le_mul_of_nonneg_left (hscale i).2 (abs_nonneg _)).trans hsmall

/-- The exponent is uniform over all nonzero integer polynomials of total
degree at most D. H can be any real upper bound on the height with H ≥ 2. -/
theorem polynomial_concatenations_measure (hb : 1 < b)
    (P : ι → Polynomial ℚ) (Q : ι → ℕ → ℤ)
    (hd : ∀ i, 0 < (P i).natDegree)
    (hQ : ∀ i n, 0 < n → (Q i n : ℚ) = (P i).eval (n : ℚ))
    (hpos : ∀ i n, 0 < n → 0 < Q i n)
    (hinj : Function.Injective (fun i => ((P i).natDegree, (P i).leadingCoeff))) (D : ℕ) :
    ∃ K : ℕ, ∀ (R : MvPolynomial ι ℤ) (H : ℝ), R ≠ 0 → R.totalDegree ≤ D → 2 ≤ H →
      (∀ m, |(R.coeff m : ℝ)| ≤ H) →
      1 < |MvPolynomial.aeval (fun i => concat (Q i) b) R| * H^K := by
  choose S a c hne heq _hdim hw hm using fun i =>
    concat_affine_stream_pos (P i) (hd i) hb (Q i) (hQ i) (hpos i)
  have hl (i : ι) : 0 < ((P i).leadingCoeff : ℝ) := by
    exact_mod_cast polynomial_leadingCoeff_pos (P i) (hd i) (Q i) (hQ i) (hpos i)
  have hli : Function.Injective (fun x => (weight S x, correction S x)) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    simp only [weight, correction, hw, hm, Prod.mk.injEq] at h
    obtain ⟨hdeg, hc, he⟩ := labels_injective hb (hd i) (hd j) (hl i) (hl j) h.1 h.2
    exact Prod.ext (hinj (Prod.ext hdeg (by exact_mod_cast hc))) he
  rw [show (fun i => concat (Q i) b) = _ from funext heq]
  exact measure_transfer _ (stream_measure S hb hli) a c hne D

/-- Intrinsic formulation of the power bound for a fixed finite family. -/
theorem polynomialConcat_measure (hb : 1 < b) (P : ι → Polynomial ℚ)
    (hd : ∀ i, 0 < (P i).natDegree)
    (hint : ∀ i n, 0 < (n : ℕ) → ∃ z : ℤ, 0 < z ∧ (P i).eval (n : ℚ) = (z : ℚ))
    (hinj : Function.Injective (fun i => ((P i).natDegree, (P i).leadingCoeff))) (D : ℕ) :
    ∃ K : ℕ, ∀ (R : MvPolynomial ι ℤ) (H : ℝ), R ≠ 0 → R.totalDegree ≤ D → 2 ≤ H →
      (∀ m, |(R.coeff m : ℝ)| ≤ H) →
      1 / H^K < |MvPolynomial.aeval (fun i => polynomialConcat b (P i)) R| := by
  obtain ⟨K,hK⟩ := polynomial_concatenations_measure hb P
    (fun i n => ⌊(P i).eval (n : ℚ)⌋) hd
    (fun i n hn => by obtain ⟨z,_,he⟩ := hint i n hn; simp [he])
    (fun i n hn => by obtain ⟨z,hz,he⟩ := hint i n hn; simpa [he] using hz) hinj D
  refine ⟨K,?_⟩
  intro R H hR hD hH hc
  have hpos : 0 < H := by linarith
  exact (div_lt_iff₀ (pow_pos hpos _)).mpr (hK R H hR hD hH hc)

end PolySeam
end
