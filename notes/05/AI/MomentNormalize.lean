module

public import AI.MomentFinish
public import AI.WeightsPQR

/-! Passage to the normalizations of the first three odd Lambert moments. -/

@[expose] public section
open Filter Topology MvPolynomial
namespace SeamAI

theorem affine_independent {ι : Type} {x : ι → ℂ}
    (h : AlgebraicIndependent (algebraicClosure ℚ ℂ) x)
    (c : ι → ℚ) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => 1 + (c i : ℂ) * x i) := by
  rw [← Algebra.IsAlgebraic.algebraicIndependent_iff ℚ _] at h ⊢
  let A : ι → MvPolynomial ι ℚ := fun i => 1 + C (c i) * X i
  let B : ι → MvPolynomial ι ℚ := fun i => C ((c i)⁻¹) * (X i - 1)
  have hleft : (aeval B).comp (aeval A) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X,A,map_add,map_one,map_mul,aeval_C,B,AlgHom.id_apply]
    change 1 + C (c i) * (C ((c i)⁻¹) * (X i - 1)) = X i
    rw [← mul_assoc, ← map_mul (C : ℚ →+* MvPolynomial ι ℚ), mul_inv_cancel₀ (hc i), map_one, one_mul]
    ring
  have hv : (aeval x).comp (aeval A) = aeval (fun i => 1 + (c i : ℂ) * x i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [A]
  rw [algebraicIndependent_iff]
  intro p hp
  rw [← hv, AlgHom.comp_apply] at hp
  have hz := h.eq_zero_of_aeval_eq_zero _ hp
  have he := DFunLike.congr_fun hleft p
  rw [AlgHom.comp_apply, hz, map_zero, AlgHom.id_apply] at he
  exact he.symm

theorem lacPQR_pairs_of_core (core : MomentCore)
    {α : ℂ} {u : ℕ → ℕ}
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![lacP α u, lacQ α u] ∧
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![lacP α u, lacR α u] ∧
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![lacQ α u, lacR α u] := by
  have h {s t : ℕ} (hs : s < t) := moments_of_core core ha ha0 ha1 hu hp r hr hn hl hs
  refine ⟨?_, ?_, ?_⟩
  · convert affine_independent (h (show 1 < 3 by decide)) ![-24,240]
      (by intro i; fin_cases i <;> norm_num) using 1
    funext i
    fin_cases i <;> norm_num [lacP,lacQ]
    ring
  · convert affine_independent (h (show 1 < 5 by decide)) ![-24,-504]
      (by intro i; fin_cases i <;> norm_num) using 1
    funext i
    fin_cases i <;> norm_num [lacP,lacR] <;> ring
  · convert affine_independent (h (show 3 < 5 by decide)) ![240,-504]
      (by intro i; fin_cases i <;> norm_num) using 1
    funext i
    fin_cases i <;> norm_num [lacQ,lacR]
    ring

end SeamAI

