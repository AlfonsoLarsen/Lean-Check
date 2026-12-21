module
public import AI.Weights
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! The constant 1 together with the whole countable family of moments is
linearly independent over the complex algebraic numbers. -/

@[expose] public section
open Filter Topology Polynomial
namespace SeamAI
noncomputable section

def moment (q : ℂ) (u : ℕ → ℕ) (s : ℕ) : ℂ :=
  ∑' k, (u k : ℂ) ^ s * (q ^ u k / (1 - q ^ u k))

theorem moment_summable (q : ℂ) (hq : IsAlgebraic ℚ q) (h0 : q ≠ 0) (h1 : ‖q‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k) (s : ℕ) :
    Summable (fun k => (u k : ℂ) ^ s * (q ^ u k / (1 - q ^ u k))) := by
  have hc (i : ℕ) : IsAlgebraic ℚ (((X : Polynomial ℂ)^s).coeff i) := by
    rw [coeff_X_pow]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  have hs := polynomial_summable q hq h0 h1 hu hp _ hc
  unfold polynomialRow at hs
  simpa only [eval_pow,eval_X] using hs

theorem moment_combination (q : ℂ) (hq : IsAlgebraic ℚ q) (h0 : q ≠ 0) (h1 : ‖q‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 (r:ℝ)))
    (I : Finset ℕ) (c : ℕ → ℂ) (hc : ∀ i, IsAlgebraic ℚ (c i)) (hne : ∃ i ∈ I, c i ≠ 0) :
    Transcendental ℚ (∑ i ∈ I, c i * moment q u i) := by
  let p : Polynomial ℂ := ∑ i ∈ I, monomial i (c i)
  have he (n : ℕ) : p.coeff n = if n ∈ I then c n else 0 := by
    simp only [p, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
    exact Finset.sum_ite_eq I n c
  have ha (n : ℕ) : IsAlgebraic ℚ (p.coeff n) := by
    rw [he]
    split
    · exact hc _
    · exact isAlgebraic_zero
  have hp0 : p ≠ 0 := by
    obtain ⟨i,hi,hc'⟩ := hne
    intro h
    apply hc'
    simpa only [h,coeff_zero,ite_eq_left hi] using (he i).symm
  have hsum : HasSum (polynomialRow q u p) (∑ i ∈ I, c i * moment q u i) := by
    have h := hasSum_sum (s := I) (fun i _ =>
      (moment_summable q hq h0 h1 u hu hp i).hasSum.mul_left (c i))
    unfold polynomialRow
    simpa only [p,eval_finsetSum,eval_monomial,Finset.sum_mul,mul_assoc,moment]
      using h
  rw [← hsum.tsum_eq]
  exact polynomial_transcendental q hq h0 h1 hu hp p ha hp0 r hr hn hl

/-- None denotes the constant 1 and some s denotes the Lambert moment of order s. -/
theorem moment_linear_independent (q : ℂ) (hq : IsAlgebraic ℚ q) (h0 : q ≠ 0) (h1 : ‖q‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 (r:ℝ))) :
    LinearIndependent (algebraicClosure ℚ ℂ) (Option.elim' 1 (moment q u)) := by
  rw [linearIndependent_iff']
  intro S f h
  let c : ℕ → ℂ := fun i => (f (some i) : ℂ)
  let d : ℂ := if none ∈ S then (f none : ℂ) else 0
  let I := Finset.eraseNone S
  have eq : d + ∑ i ∈ I, c i * moment q u i = 0 := by
    let g : Option ℕ → ℂ := fun i => f i • Option.elim' 1 (moment q u) i
    have he := Finset.sum_insertNone g (Finset.eraseNone S)
    rw [Finset.insertNone_eraseNone] at he
    have hsum : ∑ i ∈ S, g i = 0 := h
    by_cases hn' : none ∈ S
    · rw [Finset.insert_eq_of_mem hn',hsum] at he
      simpa only [d,ite_eq_left hn',c,I,g,Option.elim',IntermediateField.smul_def,smul_eq_mul,mul_one]
        using he.symm
    · rw [Finset.sum_insert hn',hsum,add_zero] at he
      have hz := add_left_cancel (a := g none) (by simpa only [add_zero] using he.symm :
        g none + ∑ x ∈ Finset.eraseNone S, g (some x) = g none + 0)
      simpa only [d,ite_eq_right hn',zero_add,c,I,g,Option.elim',IntermediateField.smul_def,smul_eq_mul]
        using hz
  have hc (i : ℕ) : IsAlgebraic ℚ (c i) := mem_algebraicClosure_iff.mp (f (some i)).property
  have hd : IsAlgebraic ℚ d := by
    unfold d
    split
    · exact mem_algebraicClosure_iff.mp (f none).property
    · exact isAlgebraic_zero
  have hz (i : ℕ) (hi : i ∈ I) : c i = 0 := by
    by_contra hn'
    apply moment_combination q hq h0 h1 u hu hp r hr hn hl I c hc ⟨i,hi,hn'⟩
    rw [eq_neg_of_add_eq_zero_right eq]
    exact hd.neg
  rintro (_ | i) hi
  · have hs : ∑ j ∈ I, c j * moment q u j = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hz j hj,zero_mul])
    rw [hs,add_zero] at eq
    apply Subtype.ext
    change (f none : ℂ) = 0
    simpa only [d,ite_eq_left hi] using eq
  · exact Subtype.ext (hz i (Finset.mem_eraseNone.mpr hi))

end
end SeamAI
