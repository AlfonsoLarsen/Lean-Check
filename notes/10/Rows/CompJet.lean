module
public import AI.MomentReturn
public import Rows.Basic

/-! Multiplicative backward transport. A row step and its inverse are products
of principal units with scalar monomials, so the bound on the degree in the
prefix variables is preserved under transport. -/
@[expose] public section
open Kepler.Moving Seam Star SeamAI
namespace RowAI

variable {K : Type} [Field K] {B : Subfield K} {S : Subring K} {X x y a c : K}
  {m N : ℕ} {κ : Type} {f : κ → K}

private lemma mask_shape {i : ℕ} (hi : 0 < i) (hm : 0 < m) (hc : c ∈ B)
    (ha : a ∈ B) (hx : x = X^m*c) :
    ∃ n : ℕ, 0 < n ∧ ∃ l ∈ B, ∃ r ∈ B, ∃ t ∈ B,
      rowMask a i x = (1-X^n*l)*(1-X^n*r)/(1-X^n*t)^2 := by
  refine ⟨m*i, Nat.mul_pos hm hi, (c/a)^i, B.pow_mem (B.div_mem hc ha) i,
    (a*c)^i, B.pow_mem (B.mul_mem ha hc) i, c^i, B.pow_mem hc i, ?_⟩
  rw [rowMask, hx, mul_div_assoc (X^m) c a, show a * (X^m * c) = X^m * (a*c) by ring]
  simp only [mul_pow, pow_mul]

private lemma factor_unit (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hst : Stable S X) (hm : 0 < m) (hc : c ∈ B) :
    1-X^m*c ≠ 0 ∧ (1-X^m*c)⁻¹ ∈ S := by
  apply hst.unit (y := 1) _ (by simp) one_ne_zero
  rw [sub_right_comm, sub_self, zero_sub]
  exact scNeg (Scaled.weaken (i:=m) ⟨c,hBS hc,rfl⟩ hX hm)

private lemma factor_jet (hBS : B.toSubring ≤ S) (hX : X ∈ S) (hf : ∀ i, f i ∈ S)
    (hc : c ∈ B) (hy : JetSpan B S X N f y) :
    JetSpan B S X N f ((1-X^m*c)*y) := by
  rw [sub_mul, one_mul, mul_comm (X^m), mul_assoc]
  exact hy.sub ((hy.shift hBS hX hf m).coe_mul hBS hc)

private lemma inv_factor_jet (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hst : Stable S X) (hf : ∀ i, f i ∈ S)
    (hm : 0 < m) (hc : c ∈ B) (hy : JetSpan B S X N f y) :
    JetSpan B S X N f ((1-X^m*c)⁻¹*y) := by
  obtain ⟨hn,hi⟩ := factor_unit hBS hX hst hm hc
  have h := moment_jet_lambert hBS hX hf hm hc rfl hi hn hy
  rw [show (1-X^m*c)⁻¹*y = y + X^m*c / (1-X^m*c)*y by field_simp; ring]
  exact hy.add h

lemma mask_jet_inv (hBS : B.toSubring ≤ S) (hX : X ∈ S) (hst : Stable S X)
    (hf : ∀ i, f i ∈ S) {i : ℕ} (hi : 0 < i) (hm : 0 < m) (hc : c ∈ B)
    (ha : a ∈ B) (hx : x = X^m*c) (hy : JetSpan B S X N f y) :
    JetSpan B S X N f ((rowMask a i x)⁻¹*y) := by
  obtain ⟨n,hn,l,hl,r,hr,t,ht,he⟩ := mask_shape hi hm hc ha hx
  rw [he, inv_div, div_eq_mul_inv, mul_inv_rev, sq, mul_assoc, mul_assoc, mul_assoc]
  exact factor_jet hBS hX hf ht (factor_jet hBS hX hf ht
      (inv_factor_jet hBS hX hst hf hn hr (inv_factor_jet hBS hX hst hf hn hl hy)))

lemma mask_ne (hBS : B.toSubring ≤ S) (hX : X ∈ S) (hst : Stable S X)
    {i : ℕ} (hi : 0 < i) (hm : 0 < m) (hc : c ∈ B)
    (ha : a ∈ B) (hx : x = X^m*c) : rowMask a i x ≠ 0 := by
  obtain ⟨n,hn,l,hl,r,hr,t,ht,he⟩ := mask_shape hi hm hc ha hx
  rw [he]
  exact div_ne_zero (mul_ne_zero (factor_unit hBS hX hst hn hl).1
    (factor_unit hBS hX hst hn hr).1) (pow_ne_zero _ (factor_unit hBS hX hst hn ht).1)

lemma mask_close (hBS : B.toSubring ≤ S) (hX : X ∈ S) (hst : Stable S X)
    {i : ℕ} (hi : 0 < i) (hm : 0 < m) (hc : c ∈ B)
    (ha : a ∈ B) (hx : x = X^m*c) : Scaled S X 1 (rowMask a i x - 1) := by
  obtain ⟨n,hn,l,hl,r,hr,t,ht,he⟩ := mask_shape hi hm hc ha hx
  obtain ⟨h0,hI⟩ := factor_unit hBS hX hst hn ht
  let v := l*r - t*t
  have hv : v ∈ B := B.sub_mem (B.mul_mem hl hr) (B.mul_mem ht ht)
  have h1 : t+t-l-r + X^n * v ∈ S :=
    S.add_mem (hBS (B.sub_mem (B.sub_mem (B.add_mem ht ht) hl) hr))
      (S.mul_mem (S.pow_mem hX n) (hBS hv))
  rw [he, div_sub_one (pow_ne_zero 2 h0), div_eq_mul_inv, ← inv_pow]
  apply scMul _ (S.pow_mem hI _)
  refine Scaled.weaken (i:=n) ⟨_,h1,?_⟩ hX hn
  unfold v
  ring

/-- Independently replacing each factor only changes the jet coefficients. -/
private lemma transport_prod {ι : Type} [Fintype ι] (z z' d : ι → K)
    (hstep : ∀ i, z' i = z i * d i)
    (hn : ∀ i, d i ≠ 0)
    (hmul : ∀ i w, JetSpan B S X N f w → JetSpan B S X N f ((d i)⁻¹ * w))
    (p : ι → ℕ) (h : JetSpan B S X N f (∏ i, z' i ^ p i)) :
    JetSpan B S X N f (∏ i, z i ^ p i) := by
  have recpow (i : ι) (j : ℕ) (w : K) (hw : JetSpan B S X N f w) :
      JetSpan B S X N f (((d i)⁻¹)^j * w) := by
    induction j with
    | zero => simpa only [pow_zero, one_mul]
    | succ j ih => rw [pow_succ', mul_assoc]; exact hmul i _ ih
  have aux (s : Finset ι) : JetSpan B S X N f ((∏ i ∈ s, ((d i)⁻¹)^(p i)) * (∏ i, z' i ^ p i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, one_mul]
    | insert i t ht ih => rw [Finset.prod_insert ht, mul_assoc]; exact recpow i _ _ ih
  have he (i : ι) : (d i)⁻¹ * z' i = z i := by
    rw [hstep, mul_comm (z i), inv_mul_cancel_left₀ (hn i)]
  have hprod := aux Finset.univ
  rw [← Finset.prod_mul_distrib] at hprod
  simpa only [← mul_pow, he] using hprod

lemma transport_row {ι : Type} [Fintype ι] (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hst : Stable S X) (hf : ∀ i, f i ∈ S) (hm : 0 < m) (hc : c ∈ B)
    (ha : a ∈ B) (hx : x = X^m*c)
    (s : ι → ℕ) (hs : ∀ i, 0 < s i) (z z' : ι → K)
    (hstep : ∀ i, z' i = z i * rowMask a (s i) x)
    (p : ι → ℕ) (h : JetSpan B S X N f (∏ i, z' i ^ p i)) :
    JetSpan B S X N f (∏ i, z i ^ p i) :=
  transport_prod z z' _ hstep (fun i => mask_ne hBS hX hst (hs i) hm hc ha hx)
    (fun i _ hw => mask_jet_inv hBS hX hst hf (hs i) hm hc ha hx hw) p h

end RowAI

