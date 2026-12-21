module
public import F.DescVar
public import AI.Newton

/-!
# Passing a moving small-value relation to the scale variable

The descent factor takes values in the given subring throughout.
Consequently multiplication by it preserves every prescribed scale order.
-/

@[expose] public section
open MvPolynomial Kepler.Moving SeamAI Filter

namespace Fred

variable {ι K : Type} [Field K] {B : Subfield K}

theorem descentScaledVar (R : Subfield K) (X : K) (z : ι → K)
    (hz : ∀ i, IsIntegral (Subfield.closure ((R : Set K) ∪ {X})) (z i))
    (P : MvPolynomial ι B) (hP : P ≠ 0) (hB : B ≤ R)
    (S : Subring K) (hR : R.toSubring ≤ S) (hx : X ∈ S) (hZ : ∀ i, z i ∈ S) :
    ∃ G : MvPolynomial ι (Polynomial R), G ≠ 0 ∧
      ∀ (y : ι → K) (_ : ∀ i, y i ∈ S) (N : ℕ),
        Scaled S X N (aeval (fun i => z i + y i) P) →
        Scaled S X N (eval y (G.map (Polynomial.eval₂RingHom R.subtype X))) := by
  obtain ⟨G,H,hG,he,hH⟩ := descendVar R X z hz P hP hB S hR hx hZ
  refine ⟨G,hG,?_⟩
  intro y hy N h
  have hv : eval y H ∈ S := by
    rw [eval_eq]
    exact S.sum_mem fun m _ => S.mul_mem (hH m) (S.prod_mem fun i _ => S.pow_mem (hy i) _)
  rw [he,map_mul]
  refine scMul ?_ hv
  rw [← aeval_eq_eval,comp_aeval_apply]
  simp only [map_add,aeval_X,aeval_C,Algebra.algebraMap_self, RingHom.id_apply]
  rw [aeval_eq_eval,eval_map,← aeval_def]
  simpa only [add_comm] using h

/-- The residual relation survives at all scale orders after replacing
the prefix sequence with the polynomial truncations of its tail. -/
theorem jumpVar (R : Subfield K) (S : Subring K) (X : K) (hR : R.toSubring ≤ S)
    (hx : X ∈ S) (z : ι → K)
    (hz : ∀ i, IsIntegral (Subfield.closure ((R : Set K) ∪ {X})) (z i))
    (hZ : ∀ i, z i ∈ S) (P : MvPolynomial ι B) (hP : P ≠ 0) (hB : B ≤ R)
    (w : ℕ → ι → K) (hw : w 0 = z) (d : ι → ℕ)
    (hstep : ∀ i j, ∃ a ∈ R, a ≠ 0 ∧ w (j+1) i - w j i = X^(d i^j)*a)
    (hsmall : ∀ N : ℕ, ∀ᶠ j : ℕ in atTop, Scaled S X N (aeval (w j) P)) :
    ∃ (G : MvPolynomial ι (Polynomial R)) (a : ι → ℕ → R), G ≠ 0 ∧
      (∀ i t, a i t ≠ 0) ∧ (∀ N : ℕ, ∀ᶠ j : ℕ in atTop,
        Scaled S X N (eval (fun i => ∑ t ∈ Finset.range j, X^(d i^t) * (a i t:K))
          (G.map (Polynomial.eval₂RingHom R.subtype X)))) := by
  obtain ⟨G,hG,h⟩ := descentScaledVar R X z hz P hP hB S hR hx hZ
  choose c hc hcs using hstep
  let a : ι → ℕ → R := fun i j => ⟨c i j,hc i j⟩
  have ha (i : ι) (j : ℕ) : a i j ≠ 0 := fun he => (hcs i j).1 (congrArg R.subtype he)
  refine ⟨G,a,hG,ha,?_⟩
  intro N
  filter_upwards [hsmall N] with j hj
  apply h _ (fun i => S.sum_mem fun t _ => S.mul_mem (S.pow_mem hx _) (hR (hc i t)))
  have eq : (fun i => z i + ∑ t ∈ Finset.range j, X^(d i^t) * (a i t:K)) = w j := by
    funext i
    have e (t : ℕ) : X^(d i^t) * (a i t:K) = w (t+1) i - w t i := (hcs i t).2.symm
    simp_rw [e]
    rw [Finset.sum_range_sub (fun t => w t i), hw, add_sub_cancel]
  rwa [eq]

#print axioms jumpVar

end Fred
