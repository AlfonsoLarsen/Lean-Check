module
public import PolySeam.StreamFromCoeffs
public import PolySeam.GeometryData
public import PolySeam.PhaseInput
public import PolySeam.Theorem

@[expose] public section
/-! # One computable bound for a finite family of polynomials

The rational coefficient arrays determine the phases, the size of the
degree box, and the stream estimates including any deleted prefixes.
-/
namespace PolySeam.Effective

open Finset
variable {ι : Type} {b : ℕ}

/-- The two asymptotic coefficients depend only on the degree and the
leading coefficient of each polynomial, together with the common base. -/
def phases (b : ℕ) (d : ι → ℕ) (a : ι → ℕ → ℚ) : PhaseInput ι :=
  ⟨b, d, fun i => a i (d i)⟩

/-- A common natural bound, also defined on empty coefficient families. -/
def familyB [Fintype ι] (b D : ℕ) (d : ι → ℕ) (a : ι → ℕ → ℚ) : ℕ :=
  max (max b (Fintype.card ι)) (max ((D+1)^(Fintype.card ι))
    (univ.sup fun i => max (streamFromCoeffs b (d i) (a i))
      (max ⌈a i (d i)⌉₊ ⌈1 / a i (d i)⌉₊)))

private theorem familyB_spec [Fintype ι] (b D : ℕ) (P : ι → Polynomial ℚ) :
    let B := familyB b D (fun i => (P i).natDegree) (fun i => (P i).coeff)
    b ≤ B ∧ Fintype.card ι ≤ B ∧ (D+1)^(Fintype.card ι) ≤ B ∧
    ∀ i, streamEstimate (P i) b ≤ B ∧ ((P i).leadingCoeff : ℝ) ≤ B ∧
      1 / ((P i).leadingCoeff : ℝ) ≤ B := by
  let B := familyB b D (fun i => (P i).natDegree) (fun i => (P i).coeff)
  have hceil (x : ℚ) (hx : ⌈x⌉₊ ≤ B) : (x:ℝ) ≤ B := by
    exact_mod_cast (Nat.le_ceil x).trans (Nat.cast_le.mpr hx)
  refine ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro i
  have h : max (streamFromCoeffs b (P i).natDegree (P i).coeff)
      (max ⌈(P i).leadingCoeff⌉₊ ⌈1 / (P i).leadingCoeff⌉₊) ≤ B := by
    apply le_trans _ (le_max_right _ _)
    apply le_trans _ (le_max_right _ _)
    exact le_sup (f := fun j => max (streamFromCoeffs b (P j).natDegree (P j).coeff)
      (max ⌈(P j).leadingCoeff⌉₊ ⌈1 / (P j).leadingCoeff⌉₊)) (mem_univ i)
  rw [streamFromCoeffs_eq, max_le_iff, max_le_iff] at h
  refine ⟨h.1, hceil _ h.2.1, ?_⟩
  simpa only [Rat.cast_div, Rat.cast_one] using hceil _ h.2.2

/-- Package the effective streams, phase estimates and affine relations
required by the height transfer, uniformly across the finite family. -/
theorem family_data [Fintype ι] (hb : 1 < b)
    (P : ι → Polynomial ℚ) (hd : ∀ i, 0 < (P i).natDegree)
    (hint : ∀ i n, 0 < (n : ℕ) → ∃ z : ℤ, 0 < z ∧ (P i).eval (n : ℚ) = (z : ℚ))
    (hinj : Function.Injective (fun i => ((P i).natDegree, (P i).leadingCoeff))) (D : ℕ) :
    let B := familyB b D (fun i => (P i).natDegree) (fun i => (P i).coeff)
    let f := phases b (fun i => (P i).natDegree) (fun i => (P i).coeff)
    ∃ S : ι → Stream b, Data S B ∧ f.Valid ∧ weight S = f.w ∧ correction S = f.m ∧
      Function.Injective (fun x => (weight S x, correction S x)) ∧
      (∀ i, polynomialConcat b (P i) =
        (affineA (P i) b : ℝ) + (affineC (P i) b : ℝ) * (S i).x) ∧
      Fintype.card ι ≤ B ∧ (D+1)^(Fintype.card ι) ≤ B ∧
      (∀ i, streamEstimate (P i) b ≤ B) := by
  let B := familyB b D (fun i => (P i).natDegree) (fun i => (P i).coeff)
  let Q := fun i n => digitInput (P i) n
  have hQ (i) (n : ℕ) (hn : 0 < n) : (Q i n : ℚ) = (P i).eval (n:ℚ) := by
    obtain ⟨z, _, he⟩ := hint i n hn
    simp [Q, digitInput, he]
  have hpos (i) (n : ℕ) (hn : 0 < n) : 0 < Q i n := by
    obtain ⟨z, hz, he⟩ := hint i n hn
    simpa [Q, digitInput, he] using hz
  have hc (i) := polynomial_leadingCoeff_pos (P i) (hd i) (Q i) (hQ i) (hpos i)
  have hl (i) : 0 < ((P i).leadingCoeff : ℝ) := by exact_mod_cast hc i
  choose S _hne heq hdim hw hm hbounds herr using fun i =>
    effective_concat_stream (P i) (hd i) hb (Q i) (hQ i) (hpos i)
  obtain ⟨hbB,hcard,hbox,hmax⟩ := familyB_spec b D P
  have hB : 1 ≤ B := hb.le.trans hbB
  have hstream (i) : streamEstimate (P i) b ≤ B := (hmax i).1
  have hdB (i) : (P i).natDegree ≤ B :=
    (Nat.le_succ _).trans ((degree_le_streamEstimate (P i) b).trans (hstream i))
  have hu (i) : ((P i).leadingCoeff : ℝ) ≤ B := (hmax i).2.1
  have hi (i) : 1 / ((P i).leadingCoeff : ℝ) ≤ B := (hmax i).2.2
  have hli : Function.Injective (fun x => (weight S x, correction S x)) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    simp only [weight, correction, hw, hm, Prod.mk.injEq] at h
    obtain ⟨hdeg, hec, he⟩ := labels_injective hb (hd i) (hd j) (hl i) (hl j) h.1 h.2
    exact Prod.ext (hinj (Prod.ext hdeg (by exact_mod_cast hec))) he
  refine ⟨S, ?_, ⟨hb,hd,hc⟩, ?_, ?_, hli, heq, hcard, hbox, hstream⟩
  · refine ⟨hb, streamBound_family hb hB hstream hbounds,
      fun i => (hdim i).le.trans (hdB i), ?_, ?_, ?_, ?_⟩
    · intro i n h k hk
      rw [hdim] at hk
      rw [hw, hm]
      exact (herr i n h k hk).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hstream i)) (by positivity))
    · intro i R k hk
      rw [hm]
      exact (phase_upper hb (hd i) (hl i) hbB (hdB i) (hu i) (hi i) R k hk).2
    · intro i L hL k hk
      rw [hw]
      exact (phase_small hb (hd i) (hl i) hbB (hdB i) (hu i) (hi i) hL k hk).1
    · intro i L hL k hk
      rw [hw]
      exact phase_large hb (hd i) (hl i) hbB (hdB i) (hu i) (hi i) hL k hk
  · funext x
    rw [weight, hw]
    rfl
  · funext x
    rw [correction, hm]
    rfl

end PolySeam.Effective

#print axioms PolySeam.Effective.family_data
