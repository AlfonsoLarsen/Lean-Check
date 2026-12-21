module
public import AI.Recover

/-! A moment step changes both coordinates. Its first jet is the directional
derivative with the two moment weights, the Lambert denominator affecting
only orders two and higher. -/

@[expose] public section
open Kepler.Moving Star MvPolynomial
namespace SeamAI
noncomputable section
variable {K : Type} [Field K] {U x y : K} {S : Subring K} {F : Subfield K}

private lemma moment_quadratic (hU : U ∈ S) {n : ℕ} (hn : 0 < n)
    (hx : Scaled S U n x) (hy : Scaled S U n y) :
    Scaled S U (n + 1) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  apply Scaled.weaken (i := n + n) _ hU (by omega)
  refine ⟨a * b, S.mul_mem ha hb, ?_⟩
  rw [pow_add]
  ring

lemma moment_step_error (hu : U ∈ S) {w : ℕ} (hw : 0 < w) (ix : Initial S U w x)
    (hi : (1-x)⁻¹ ∈ S) (hne : 1-x ≠ 0)
    {co z z' : K} (hc : co ∈ S) (he : z' = z + co * (x/(1-x))) :
    Scaled S U (w+1) (z' - z - co*x) := by
  rw [he]
  convert scMul (moment_quadratic hu hw (ix.scaled hu) (ix.scaled hu))
    (S.mul_mem hc hi) using 1
  field_simp
  ring

variable [CharZero K]

lemma moment_taylor (hu : U ∈ S) {w : ℕ} (hw : 0 < w) (hx : Scaled S U w x)
    (hrat : ∀ c : ℚ, algebraMap ℚ K c ∈ S)
    {z z' c : Fin 2 → K} (hz : ∀ j, z j ∈ S) (hc : ∀ j, c j ∈ S)
    (hstep : ∀ j, Scaled S U (w+1) (z' j - z j - c j*x))
    (H : MvPolynomial (Fin 2) ℚ) :
    Scaled S U (w+1) (aeval z' H - aeval z H - x * (c 0 * aeval z (pderiv 0 H)
       + c 1 * aeval z (pderiv 1 H))) := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, sub_self, pderiv_C, map_zero, mul_zero, add_zero]
    exact scZero ..
  | add p q hp hq =>
    simp only [map_add]
    convert scAdd hp hq using 1
    ring
  | mul_X p j hp =>
    have hd : Scaled S U w (z' j - z j) := by
       have h := (hstep j).weaken hu (Nat.le_succ w)
       simpa only [mul_comm x (c j), sub_add_cancel] using scAdd h (scMul hx (hc j))
    have hdz : z' j ∈ S := by simpa only [sub_add_cancel] using S.add_mem (scMem hu hd) (hz j)
    have hb := scMul hp hdz
    have hg := scMul (hstep j) (aeval_rat_mem hrat hz p)
    have he := scMul (moment_quadratic hu hw hx hd)
       (S.add_mem (S.mul_mem (hc 0) (aeval_rat_mem hrat hz (pderiv 0 p)))
         (S.mul_mem (hc 1) (aeval_rat_mem hrat hz (pderiv 1 p))))
    have hall := scAdd (scAdd hb hg) he
    by_cases hj : j = 0
    · subst j
      simp only [pderiv_mul, map_add, map_mul, aeval_X, pderiv_X_self,
             pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1), map_one, map_zero]
      convert hall using 1
      ring
    · have hj' : j=1 := by omega
      subst j
      simp only [pderiv_mul, map_add, map_mul, aeval_X, pderiv_X_self,
             pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0), map_one, map_zero]
      convert hall using 1
      ring

lemma decode_moment (hu : U ∈ S) (hU : U ≠ 0) (hs : Stable S U) {w d : ℕ}
    (hd : 0 < d) (hi : (d:K)⁻¹ ∈ S) (hw : 0 < w) (ix : Initial S U w x)
    (hp : x^d ∈ F) (hrat : ∀ c : ℚ, algebraMap ℚ K c ∈ near F S U)
    {z z' : Fin 2 → K} (hz : ∀ j, z j ∈ near F S U)
    {c : Fin 2 → K} (hc : ∀ j, c j ∈ near F S U)
    (hstep : ∀ j, Scaled S U (w+1) (z' j - z j - c j*x))
    (H : MvPolynomial (Fin 2) ℚ) (hh : Scaled S U (w+1) (aeval z' H))
    (hd0 : c 0 * aeval z (pderiv 0 H) + c 1 * aeval z (pderiv 1 H) ≠ 0)
    (hdi : (c 0 * aeval z (pderiv 0 H) + c 1 * aeval z (pderiv 1 H))⁻¹ ∈ S) :
    x ∈ near F S U := by
  have ht := moment_taylor hu hw (ix.scaled hu) (fun t => (hrat t).1) (fun j => (hz j).1)
     (fun j => (hc j).1) hstep H
  apply decode hu hU hs hd hi ix hp (aeval_rat_mem hrat hz H)
    ((near F S U).add_mem ((near F S U).mul_mem (hc 0) (aeval_rat_mem hrat hz (pderiv 0 H)))
      ((near F S U).mul_mem (hc 1) (aeval_rat_mem hrat hz (pderiv 1 H)))) hd0 hdi
  convert scAdd hh (scNeg ht) using 1
  ring
end
end SeamAI
