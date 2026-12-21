module
public import AI.MomentDetect

/-! First order detection for a finite collection of coordinates, with an
arbitrary direction that can vary along the sequence. -/

@[expose] public section
open Kepler.Moving Star MvPolynomial
namespace SeamAI
noncomputable section
variable {K : Type} [Field K] [CharZero K] {U x : K} {S : Subring K} {F : Subfield K}
  {ι : Type}

lemma many_aeval_rat_mem (hrat : ∀ c : ℚ, algebraMap ℚ K c ∈ S)
    {z : ι → K} (hz : ∀ j, z j ∈ S) (H : MvPolynomial ι ℚ) :
    aeval z H ∈ S := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hrat c
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz j)

variable [Fintype ι] [DecidableEq ι]

private lemma deriv_step (z c : ι → K) (p : MvPolynomial ι ℚ) (j : ι) :
    (∑ i, c i * aeval z (pderiv i (p * X j))) =
    (∑ i, c i * aeval z (pderiv i p)) * z j + c j * aeval z p := by
  simp only [pderiv_mul, map_add, map_mul, aeval_X, mul_add, Finset.sum_add_distrib,
    ← mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [pderiv_X_self, map_one, mul_one]
  · intro i _ hij
    rw [pderiv_X_of_ne (Ne.symm hij), map_zero, mul_zero]
  · simp

lemma many_taylor (hu : U ∈ S) {w : ℕ} (hw : 0 < w) (hx : Scaled S U w x)
    (hrat : ∀ c : ℚ, algebraMap ℚ K c ∈ S)
    {z z' c : ι → K} (hz : ∀ j, z j ∈ S) (hc : ∀ j, c j ∈ S)
    (hstep : ∀ j, Scaled S U (w+1) (z' j - z j - c j*x))
    (H : MvPolynomial ι ℚ) :
    Scaled S U (w+1) (aeval z' H - aeval z H - x * (∑ i, c i * aeval z (pderiv i H))) := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, sub_self, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
    exact scZero ..
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    convert scAdd hp hq using 1
    ring
  | mul_X p j hp =>
    have hd : Scaled S U w (z' j - z j) := by
      have h := (hstep j).weaken hu (Nat.le_succ w)
      simpa only [mul_comm x (c j), sub_add_cancel] using scAdd h (scMul hx (hc j))
    have hdz : z' j ∈ S := by simpa only [sub_add_cancel] using S.add_mem (scMem hu hd) (hz j)
    have hb := scMul hp hdz
    have hg := scMul (hstep j) (many_aeval_rat_mem hrat hz p)
    have hq : Scaled S U (w+1) (x * (z' j - z j)) := by
      obtain ⟨a,ha,ha'⟩ := hx
      obtain ⟨b,hb',hb''⟩ := hd
      apply Scaled.weaken (i := w + w) _ hu (by omega)
      exact ⟨a*b, S.mul_mem ha hb', by rw [pow_add,ha',hb'']; ring⟩
    have he := scMul hq (S.sum_mem (t := Finset.univ) fun i _ =>
       S.mul_mem (hc i) (many_aeval_rat_mem hrat hz (pderiv i p)))
    rw [deriv_step, map_mul, map_mul, aeval_X, aeval_X]
    convert scAdd (scAdd hb hg) he using 1
    ring

lemma decode_many (hu : U ∈ S) (hU : U ≠ 0) (hs : Stable S U) {w d : ℕ}
    (hd : 0 < d) (hi : (d:K)⁻¹ ∈ S) (hw : 0 < w) (ix : Initial S U w x)
    (hp : x^d ∈ F) (hrat : ∀ c : ℚ, algebraMap ℚ K c ∈ near F S U)
    {z z' : ι → K} (hz : ∀ j, z j ∈ near F S U)
    {c : ι → K} (hc : ∀ j, c j ∈ near F S U)
    (hstep : ∀ j, Scaled S U (w+1) (z' j - z j - c j*x))
    (H : MvPolynomial ι ℚ) (hh : Scaled S U (w+1) (aeval z' H))
    (hd0 : ∑ i, c i * aeval z (pderiv i H) ≠ 0)
    (hdi : (∑ i, c i * aeval z (pderiv i H))⁻¹ ∈ S) :
    x ∈ near F S U := by
  have ht := many_taylor hu hw (ix.scaled hu) (fun t => (hrat t).1) (fun j => (hz j).1)
     (fun j => (hc j).1) hstep H
  apply decode hu hU hs hd hi ix hp (many_aeval_rat_mem hrat hz H)
    ((near F S U).sum_mem fun i _ =>
      (near F S U).mul_mem (hc i) (many_aeval_rat_mem hrat hz (pderiv i H))) hd0 hdi
  convert scAdd hh (scNeg ht) using 1
  ring

end
end SeamAI
