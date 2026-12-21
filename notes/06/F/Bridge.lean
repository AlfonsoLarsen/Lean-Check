module
public import F.Construct
public import F.Extract
public import AI.Newton

/-! Passage to a formal identity by stabilization at every coefficient.
No completion of the field of sequences is necessary. -/
@[expose] public section
open Kepler.Moving Filter
namespace Fred
variable {ι K : Type} [Field K] {R : Subfield K} {S : Subring K} {X : K}

theorem coeff_loss (hR : R.toSubring ≤ S) (hX : X ≠ 0) (hx : X ∈ S)
    (htiny : ∀ v ∈ S, X * v ≠ -1) (p : Polynomial R) (N : ℕ)
    (hs : Scaled S X (N+1) (p.eval₂ R.subtype X)) : p.coeff N = 0 := by
  have hm (q : Polynomial R) : q.eval₂ R.subtype X ∈ S := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [Polynomial.eval₂_monomial]
      exact S.mul_mem (hR a.property) (S.pow_mem hx _)
  have aux (n : ℕ) (q : Polynomial R) (h : Scaled S X (n+1) (q.eval₂ R.subtype X)) :
      q.coeff 0 = 0 ∧ Scaled S X n (q.divX.eval₂ R.subtype X) := by
    obtain ⟨y,hy,he⟩ := h
    have H := congrArg (Polynomial.eval₂ R.subtype X) q.divX_mul_X_add
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C, he, pow_succ] at H
    have h0 : q.coeff 0 = 0 := by
      by_contra hn
      have hnc : R.subtype (q.coeff 0) ≠ 0 := (map_ne_zero_iff _ R.subtype_injective).mpr hn
      apply htiny ((q.divX.eval₂ R.subtype X - X^n * y) * R.subtype (q.coeff 0)⁻¹)
        (S.mul_mem (S.sub_mem (hm _) (S.mul_mem (S.pow_mem hx n) hy))
          (hR (R.inv_mem (q.coeff 0).property)))
      rw [← mul_assoc, show X * (q.divX.eval₂ R.subtype X - X^n * y)
        = -R.subtype (q.coeff 0) by linear_combination H, map_inv₀, neg_mul, mul_inv_cancel₀ hnc]
    rw [h0, map_zero, add_zero] at H
    exact ⟨h0,y,hy,mul_right_cancel₀ hX (H.trans (by ring))⟩
  induction N generalizing p with
  | zero => exact (aux _ _ hs).1
  | succ n ih =>
    rw [← Polynomial.coeff_divX]
    exact ih _ (aux _ _ hs).2

private theorem compat (R : Subfield K) (X : K) (p : ι → Polynomial R)
    (G : MvPolynomial ι (Polynomial R)) :
    (MvPolynomial.aeval p G).eval₂ R.subtype X =
      MvPolynomial.eval (fun i => (p i).eval₂ R.subtype X)
        (G.map (Polynomial.eval₂RingHom R.subtype X)) := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, MvPolynomial.map_C,
      MvPolynomial.eval_C]
    rfl
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,MvPolynomial.aeval_X,map_mul,
      MvPolynomial.map_X,map_mul,MvPolynomial.eval_X]

theorem bridge [CharZero K] (R : Subfield K) (S : Subring K) (X : K)
    (hR : R.toSubring ≤ S) (hx : X ∈ S) (hx0 : X ≠ 0) (htiny : ∀ v ∈ S, X*v ≠ -1)
    (G : MvPolynomial ι (Polynomial R)) (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (a : ι → ℕ → R) (ha : ∀ i t, a i t ≠ 0)
    (h : ∀ N : ℕ, ∀ᶠ j : ℕ in atTop, Scaled S X N
      (MvPolynomial.eval (fun i => ∑ t ∈ Finset.range j, X^(d i^t) * (a i t:K))
        (G.map (Polynomial.eval₂RingHom R.subtype X))))
    (hp : Pick d) (hG : G ≠ 0) : False := by
  classical
  choose f hf hstab using fun i => construct (d i) (hd i) (a i)
  have hsup (i) (n : ℕ) : PowerSeries.coeff n (f i) ≠ 0 ↔ ∃ j : ℕ, n = d i ^ j := by
    rw [hf i n]
    exact ⟨fun ⟨j,hj,_⟩ => ⟨j,hj⟩,fun ⟨j,hj⟩ => ⟨j,hj,ha i j⟩⟩
  apply extract d hp f hsup G hG
  let p (j : ℕ) (i : ι) := ∑ t ∈ Finset.range j, (Polynomial.X : Polynomial R)^(d i^t) *
    Polynomial.C (a i t)
  apply PowerSeries.ext
  intro n
  obtain ⟨j,hj,hj'⟩ := ((coeff_stable f p hstab G n).and (h (n+1))).exists
  rw [map_zero,← hj]
  apply coeff_loss hR hx0 hx htiny
  rw [compat]
  have he (i : ι) : (p j i).eval₂ R.subtype X =
      ∑ t ∈ Finset.range j, X^(d i^t) * (a i t:K) := by
    change Polynomial.eval₂RingHom R.subtype X (p j i) = _
    unfold p
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    change ((Polynomial.X : Polynomial R)^(d i^t) * Polynomial.C (a i t)).eval₂ R.subtype X = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rfl
  simp_rw [he]
  exact hj'
end Fred
