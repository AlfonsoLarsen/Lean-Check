import Mathlib

/-!
# Lambert in the complex plane, stage 2: suppressible directions

Section 2 of the paper. Let `F` be a nonzero polynomial of least total degree vanishing at a
point `V`. If the directional derivative of `F` along a constant vector `d` vanishes at `V`,
then that directional derivative is the zero polynomial, and in characteristic zero `F` is
invariant under every translation in the direction `d`:

  `F (Y + t • d) = F Y`  for all `Y` and `t`.

This is what allows the paper to remove a whole direction "with any amplitude, even variable".
-/

open MvPolynomial

namespace LambertC

variable {σ K : Type*} [Fintype σ] [Field K]

/-- The directional derivative `∂_d F = ∑ᵢ dᵢ ∂ᵢF`. -/
noncomputable def dirDeriv (d : σ → K) (F : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ i, d i • pderiv i F

omit [Fintype σ] in
/-- A monomial of a partial derivative has degree one less than some monomial of `F`. -/
theorem degree_succ_le_of_mem_support_pderiv {F : MvPolynomial σ K} {i : σ} {m : σ →₀ ℕ}
    (hm : m ∈ (pderiv i F).support) : (m.sum fun _ e => e) + 1 ≤ F.totalDegree := by
  have hn := mem_support_iff.mp hm
  rw [coeff_pderiv] at hn
  have hm' := mem_support_iff.mpr (left_ne_zero_of_mul hn)
  have h := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h
  exact h

/-- The same bound for a directional derivative. -/
theorem degree_succ_le_of_mem_support_dirDeriv {d : σ → K} {F : MvPolynomial σ K}
    {m : σ →₀ ℕ} (hm : m ∈ (dirDeriv d F).support) :
    (m.sum fun _ e => e) + 1 ≤ F.totalDegree := by
  have hn := mem_support_iff.mp hm
  unfold dirDeriv at hn
  rw [coeff_sum] at hn
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [MvPolynomial.coeff_smul] at hi
  exact degree_succ_le_of_mem_support_pderiv (mem_support_iff.mpr (right_ne_zero_of_smul hi))

/-- A nonzero directional derivative has strictly smaller total degree. -/
theorem dirDeriv_totalDegree_lt {d : σ → K} {F : MvPolynomial σ K} (h : dirDeriv d F ≠ 0) :
    (dirDeriv d F).totalDegree < F.totalDegree := by
  obtain ⟨m, hm⟩ : (dirDeriv d F).support.Nonempty :=
    Finset.nonempty_of_ne_empty (fun he => h (support_eq_empty.mp he))
  have hpos : 0 < F.totalDegree := by
    have := degree_succ_le_of_mem_support_dirDeriv hm
    omega
  apply (Finset.sup_lt_iff hpos).mpr
  intro m' hm'
  have := degree_succ_le_of_mem_support_dirDeriv hm'
  omega

/-- **Suppressible directions, first half.** If `F` has least total degree among the nonzero
polynomials vanishing at `V`, and `∇F(V) · d = 0`, then `∂_d F` is the zero polynomial. -/
theorem dirDeriv_eq_zero_of_minimal {A : Type*} [CommRing A] [Algebra K A] {V : σ → A}
    {F : MvPolynomial σ K}
    (hmin : ∀ G : MvPolynomial σ K, G ≠ 0 → aeval V G = 0 → F.totalDegree ≤ G.totalDegree)
    {d : σ → K} (hd : aeval V (dirDeriv d F) = 0) : dirDeriv d F = 0 := by
  by_contra h
  exact absurd (hmin _ h hd) (not_le.mpr (dirDeriv_totalDegree_lt h))

/-- Chain rule: the derivative of `F (g₁(T), …, gₙ(T))`. -/
theorem derivative_aeval_mv {R : Type*} [CommRing R] [Algebra K R]
    (g : σ → Polynomial R) (F : MvPolynomial σ K) :
    Polynomial.derivative (aeval g F) =
      ∑ i, aeval g (pderiv i F) * Polynomial.derivative (g i) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.derivative_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h2 : ∑ i, aeval g (pderiv i (p * X j)) * Polynomial.derivative (g i) =
        (∑ i, aeval g (pderiv i p) * Polynomial.derivative (g i)) * g j +
          aeval g p * Polynomial.derivative (g j) := by
      simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => by ring)
      · rw [Finset.sum_eq_single j]
        · rw [pderiv_X_self, map_one, mul_one]
        · intro i _ hij
          rw [pderiv_X_of_ne (Ne.symm hij), map_zero, mul_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ j) h
    rw [h2, map_mul, aeval_X, Polynomial.derivative_mul, hp]

omit [Fintype σ] in
/-- Evaluating a composite at `t`. -/
theorem eval_aeval_mv (g : σ → Polynomial ℂ) [Algebra K ℂ] (F : MvPolynomial σ K) (t : ℂ) :
    Polynomial.eval t (aeval g F) = aeval (fun i => Polynomial.eval t (g i)) F := by
  have h := comp_aeval_apply (R := K) (f := g)
    ((Polynomial.aeval t).restrictScalars K : Polynomial ℂ →ₐ[K] ℂ) F
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h

/-- **Suppressible directions, second half.** If `∂_d F = 0`, then `F` is invariant under
every translation in the direction `d`, with any amplitude `t`. -/
theorem aeval_translate_eq [Algebra K ℂ] {d : σ → K} {F : MvPolynomial σ K}
    (hd : dirDeriv d F = 0) (Y : σ → ℂ) (t : ℂ) :
    aeval (fun i => Y i + t * algebraMap K ℂ (d i)) F = aeval Y F := by
  classical
  let g : σ → Polynomial ℂ := fun i =>
    Polynomial.C (Y i) + Polynomial.X * Polynomial.C (algebraMap K ℂ (d i))
  have hgd : ∀ i, Polynomial.derivative (g i) = Polynomial.C (algebraMap K ℂ (d i)) := by
    intro i
    simp [g]
  have hsum : aeval g (dirDeriv d F) =
      ∑ i, aeval g (pderiv i F) * Polynomial.C (algebraMap K ℂ (d i)) := by
    unfold dirDeriv
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Algebra.smul_def, Polynomial.algebraMap_apply, mul_comm]
  have hder : Polynomial.derivative (aeval g F) = 0 := by
    rw [derivative_aeval_mv]
    simp_rw [hgd]
    rw [← hsum, hd, map_zero]
  have hconst := Polynomial.eq_C_of_derivative_eq_zero hder
  have ht : Polynomial.eval t (aeval g F) = Polynomial.eval 0 (aeval g F) := by
    rw [hconst]
    simp
  have e1 : (fun i => Polynomial.eval t (g i)) = fun i => Y i + t * algebraMap K ℂ (d i) := by
    funext i
    simp only [g, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  have e0 : (fun i => Polynomial.eval 0 (g i)) = Y := by
    funext i
    simp [g]
  rw [eval_aeval_mv, eval_aeval_mv, e1, e0] at ht
  exact ht

end LambertC
