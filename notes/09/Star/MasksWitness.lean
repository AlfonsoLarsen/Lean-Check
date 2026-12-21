module

public import Star.MasksBounds

/-! Subfield-independent off-grid witnesses for varying Taylor coefficients. -/

@[expose] public section
open Filter Topology Polynomial
namespace SeamStar
noncomputable section
open Seam

/-- Taylor numerator of order d for the normalized denominator Q(0)=1. -/
def maskRemainder (P Q : Polynomial ℂ) : ℕ → Polynomial ℂ
  | 0 => P
  | d+1 =>
    let R := maskRemainder P Q d
    (R - C (R.eval 0) * Q).divX

def maskCoeff (P Q : Polynomial ℂ) (d : ℕ) : ℂ :=
  (maskRemainder P Q d).eval 0

theorem maskCoeff_one {P : Polynomial ℂ} (Q : Polynomial ℂ) (hP0 : P.eval 0 = 0) :
    maskCoeff P Q 1 = P.coeff 1 := by
  simp only [maskCoeff, maskRemainder, hP0, map_zero, zero_mul, sub_zero,
    ← coeff_zero_eq_eval_zero, coeff_divX]

private theorem map_remainder {E : Subfield ℂ} (p q : Polynomial E) (d : ℕ) :
    maskRemainder (p.map E.subtype) (q.map E.subtype) d =
      (seriesRemainder p q d).map E.subtype := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [seriesRemainder, maskRemainder]
    simp only [ih, eval_zero_map]
    ext k : 2
    simp only [coeff_divX, coeff_map, coeff_sub, coeff_C_mul, map_sub, map_mul]

theorem maskCoeff_map {E : Subfield ℂ} (p q : Polynomial E) (d : ℕ) :
    maskCoeff (p.map E.subtype) (q.map E.subtype) d = (seriesCoeff p q d : ℂ) := by
  rw [maskCoeff, map_remainder, eval_zero_map]
  rfl

/-- The witness is tested on a full group of equal limiting frequencies.
It need not be the least such frequency. Infinitely many nonzero windows suffice.
Both strict upper bounds keep the witness below the two truncation errors. -/
def MaskWitness (a b : ℕ) (α : ℂ) (u : ℕ → ℕ) (c : ℕ → ℕ → ℂ) : Prop :=
  ∀ D : ℕ, 0 < D → ∃ L J d W : ℕ, L < J ∧
    b^(J-L) * (D^2 * b^L) < a^(L+1)*b^(J-(L+1)) ∧
    ¬ b^(J-L) ∣ W ∧ W < a^J ∧ W < d*b^J ∧
    ∃ᶠ k in atTop, ∑ p ∈ (box J d).filter (fun p => wt a b J p = W),
      c (k+p.1) p.2 * α^(p.2 * u (k+p.1)) ≠ 0

theorem maskWitness_descent {E : Subfield ℂ} {α : E}
    {a b : ℕ} {u : ℕ → ℕ} {c : ℕ → ℕ → E}
    (hw : MaskWitness a b α u (fun k i => (c k i : ℂ))) :
    Witness a b α u c := by
  intro D hD
  obtain ⟨L,J,d,W,hL,hg,hnd,hA,hB,hf⟩ := hw D hD
  refine ⟨L,J,d,W,hL,hg,hnd,hA,hB,hf.mono fun k hk hz => hk ?_⟩
  have h := congrArg E.subtype hz
  simpa only [map_sum, summand, map_mul, map_pow, map_zero, Subfield.subtype_apply] using h

/-- Uniqueness for each degree v divisible by neither a nor b.
No coprimality of v with a or b is needed. -/
theorem mask_singleton {a b v : ℕ} (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (ha' : ¬ a ∣ v) (hb' : ¬ b ∣ v) {J j : ℕ} (hj : j < J)
    {p : ℕ × ℕ} (hp : p.1 < J)
    (he : wt a b J p = v * (a^j * b^(J-j))) : p = (j,v) := by
  obtain ⟨k,i⟩ := p
  change k < J at hp
  change i * (a^k * b^(J-k)) = v * (a^j * b^(J-j)) at he
  have hk1 : k ≤ j := by
    by_contra! h
    have hd : a^(j+1) ∣ v * (a^j * b^(J-j)) := by
      rw [← he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow a h) _) _
    rw [pow_succ', show v * (a^j * b^(J-j)) = (v * b^(J-j)) * a^j by ring] at hd
    have ht := Nat.dvd_of_mul_dvd_mul_right (pow_pos (show 0 < a by omega) _) hd
    exact ha' ((hc.pow_right _).dvd_of_dvd_mul_right ht)
  have hk2 : j ≤ k := by
    by_contra! h
    have hd : b^(J-j+1) ∣ v * (a^j * b^(J-j)) := by
      rw [← he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (Nat.pow_dvd_pow b (show J-j+1 ≤ J-k by omega)) _) _
    rw [pow_succ', ← mul_assoc] at hd
    have ht := Nat.dvd_of_mul_dvd_mul_right (pow_pos (show 0 < b by omega) _) hd
    exact hb' ((hc.symm.pow_right _).dvd_of_dvd_mul_right ht)
  have hkj : k = j := by omega
  subst k
  have hpos : 0 < a^j * b^(J-j) :=
    Nat.mul_pos (pow_pos (show 0 < a by omega) _) (pow_pos (show 0 < b by omega) _)
  exact Prod.ext rfl (Nat.mul_right_cancel hpos he)

/-- A single isolated degree occurring cofinally suffices even if the
other masks include identically zero numerators. -/
theorem maskWitness_of_degree {a b v : ℕ} (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (ha' : ¬ a ∣ v) (hb' : ¬ b ∣ v) {α : ℂ} (ha0 : α ≠ 0)
    (u : ℕ → ℕ) {c : ℕ → ℕ → ℂ} (hf : ∃ᶠ k in atTop, c k v ≠ 0) :
    MaskWitness a b α u c := by
  have hv : 0 < v := Nat.pos_of_ne_zero (fun e => ha' (e.symm ▸ dvd_zero _))
  intro D hD
  obtain ⟨L,J,j,d,hL,hj,hd,hg,hnd,hA,hB⟩ := choose_window hab hb hc hD hv
  let W := v*(a^j*b^(J-j))
  let T := (box J d).filter (fun p => wt a b J p = W)
  have ht : (j,v) ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hd⟩,rfl⟩
  refine ⟨L,J,d,W,hL,hg,hnd,hA,hB, Filter.frequently_atTop.mpr fun t => ?_⟩
  obtain ⟨n,hn,hc'⟩ := Filter.frequently_atTop.mp hf (t+j)
  refine ⟨n-j,by omega,?_⟩
  rw [Finset.sum_eq_single_of_mem _ ht]
  · exact mul_ne_zero (by simpa only [Nat.sub_add_cancel (show j ≤ n by omega)] using hc')
      (pow_ne_zero _ ha0)
  · intro p h hp'
    obtain ⟨hp'',he⟩ := Finset.mem_filter.mp h
    exact (hp' (mask_singleton hab hb hc ha' hb' hj
      (Finset.mem_range.mp (Finset.mem_product.mp hp'').1) he)).elim

end
end SeamStar
