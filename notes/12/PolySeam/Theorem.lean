module
public import PolySeam.Concatenation
public import PolySeam.Independence
public import PolySeam.Phase

@[expose] public section
/-! # Algebraic independence of polynomial concatenations in a fixed integer base -/
noncomputable section
namespace PolySeam

variable {ι : Type} {b : ℕ}

/-- The data Q specify the actual integer blocks. Only positive arguments matter.
The exact leading coefficient, together with the degree, distinguishes the streams. -/
theorem polynomial_concatenations_independent (hb : 1 < b)
    (P : ι → Polynomial ℚ) (Q : ι → ℕ → ℤ)
    (hd : ∀ i, 0 < (P i).natDegree)
    (hQ : ∀ i n, 0 < n → (Q i n : ℚ) = (P i).eval (n : ℚ))
    (hpos : ∀ i n, 0 < n → 0 < Q i n)
    (hinj : Function.Injective (fun i => ((P i).natDegree, (P i).leadingCoeff))) :
    AlgebraicIndependent ℚ (fun i => concat (Q i) b) := by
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
  exact affine_independent (stream_independent S hb hli) a c hne

/-- The full coefficient field consists of all complex algebraic numbers. -/
theorem polynomial_concatenations_algebraic (hb : 1 < b)
    (P : ι → Polynomial ℚ) (Q : ι → ℕ → ℤ)
    (hd : ∀ i, 0 < (P i).natDegree)
    (hQ : ∀ i n, 0 < n → (Q i n : ℚ) = (P i).eval (n : ℚ))
    (hpos : ∀ i n, 0 < n → 0 < Q i n)
    (hinj : Function.Injective (fun i => ((P i).natDegree, (P i).leadingCoeff))) :
    AlgebraicIndependent (Subalgebra.algebraicClosure ℚ ℂ) (fun i => (concat (Q i) b : ℂ)) :=
  independent_complex_algebraic (polynomial_concatenations_independent hb P Q hd hQ hpos hinj)

/-- Ordinary concatenation on polynomials with positive integral values.
The floor picks the integer representative and is exact on this domain. -/
def polynomialConcat (b : ℕ) (P : Polynomial ℚ) : ℝ :=
  concat (fun n => ⌊P.eval (n : ℚ)⌋) b

/-- Intrinsic formulation. Families may be infinite. A common base b ≥ 2 is fixed. -/
theorem polynomialConcat_independent (hb : 1 < b) (P : ι → Polynomial ℚ)
    (hd : ∀ i, 0 < (P i).natDegree)
    (hint : ∀ i n, 0 < (n : ℕ) → ∃ z : ℤ, 0 < z ∧ (P i).eval (n : ℚ) = (z : ℚ))
    (hinj : Function.Injective (fun i => ((P i).natDegree, (P i).leadingCoeff))) :
    AlgebraicIndependent (Subalgebra.algebraicClosure ℚ ℂ)
      (fun i => (polynomialConcat b (P i) : ℂ)) := by
  apply polynomial_concatenations_algebraic hb P (fun i n => ⌊(P i).eval (n : ℚ)⌋) hd _ _ hinj
  · intro i n hn
    obtain ⟨z, _, he⟩ := hint i n hn
    simp [he]
  · intro i n hn
    obtain ⟨z, hz, he⟩ := hint i n hn
    simpa [he] using hz

end PolySeam
end
