module
public import V2.Cancel

/-! The leading term argument from the moving windows, with the order replaced by a
noncancellation hypothesis that works at a complex place. -/
@[expose] public section
open Kepler.Fib Kepler.Moving
namespace Seam
variable {K : Type} [Field K] {S : Subring K} {x U : K} {i : ℕ}

lemma initial_ne_zero (hx : Initial S U i x) (hu : U ≠ 0)
    (htiny : ∀ v : K, v ∈ S → U * v ≠ -1) : x ≠ 0 := by
  obtain ⟨a, _, ha, hi, v, hv, rfl⟩ := hx
  refine mul_ne_zero (pow_ne_zero i hu) ?_
  intro h
  apply htiny _ (S.mul_mem hv hi)
  rw [← mul_assoc, eq_neg_of_add_eq_zero_right h, neg_mul, mul_inv_cancel₀ ha]

lemma initial_shift' {y : K} {w : ℕ}
    (hx : Initial S U i x) (hy : Initial S U w y) (hu : U ∈ S) :
    Initial S U (w+i) (y*x) := by
  obtain ⟨a, ha, ha0, hi, v, hv, rfl⟩ := hx
  obtain ⟨c, hc, hc0, hci, z, hz, rfl⟩ := hy
  refine ⟨c*a, mul_mem hc ha, mul_ne_zero hc0 ha0, ?_, c*v + z*(a+U*v), ?_, ?_⟩
  · rw [mul_inv_rev]
    exact mul_mem hi hci
  · exact add_mem (mul_mem hc hv) (mul_mem hz (add_mem ha (mul_mem hu hv)))
  rw [pow_add]
  ring

theorem offgrid_aux [CharZero K]
    (R S : Subring K) (hrs : R ≤ S) (hinv : ∀ x : K, x ∈ R → x ≠ 0 → x⁻¹ ∈ S)
    {U : K} (htiny : ∀ x : K, x ∈ S → U * x ≠ -1) (hU : U ≠ 0) (huS : U ∈ S)
    {b w D B : ℕ} (hb : 0 < b) (hw : 0 < w) (hD : 0 < D) (hB : 0 < B)
    (hnd : ¬ b ∣ w) (hgap : b * (D ^ 2 * B) < w)
    (f : Polynomial K) (hf : ∀ i, f.coeff i ∈ R)
    {Y : K} (hY : Initial S U w (Y - f.eval (U ^ b))) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K, (∀ i j, P i j ∈ R) ∧
      let z := evalAux P (U ^ b) Y
      z ≠ 0 ∧ ∃ v ∈ S, z = U ^ (b * (D ^ 2 * B)) * v := by
  obtain ⟨P, hP, hvan, r, hr, hne⟩ := integral_jet R hD hB f hf
  let p := composed P f
  let q := composed (dy (D := D) (B := B) P) f
  have hp : ∀ i, p.coeff i ∈ R := composed_mem R P f hP hf
  have hdp : ∀ i j, dy (D := D) (B := B) P i j ∈ R := by
    intro i j
    unfold dy
    split
    · exact R.mul_mem (nat_mem R _) (hP i _)
    · exact R.zero_mem
  have hq : ∀ i, q.coeff i ∈ R := composed_mem R _ f hdp hf
  have hz : f.eval (U ^ b) ∈ S :=
    eval_mem_subring f (fun i => hrs (hf i)) (S.pow_mem huS b)
  obtain ⟨c,hc,hEq⟩ := hY.scaled huS
  have hy : Y ∈ S := by
    rw [sub_eq_iff_eq_add.mp hEq]
    exact S.add_mem (S.mul_mem (S.pow_mem huS w) hc) hz
  obtain ⟨t, ht, htay⟩ := expand_aux P (fun i j => hrs (hP i j)) (S.pow_mem huS b) hy hz
  rw [← eval_composed, ← eval_composed, add_assoc] at htay
  -- La suma de la corrección lineal y el resto tiene orden exacto w + b * j.
  have hrq : r ∈ q.support := Polynomial.mem_support_iff.mpr hne
  obtain ⟨j, _, hmin, hj⟩ := initial_poly hrs hinv huS hb q hq ⟨r, hrq⟩
  have hjlt : b * j < w :=
    (Nat.mul_lt_mul_of_pos_left ((hmin r hrq).trans_lt hr) hb).trans hgap
  have hrest : Scaled S U (w + w) ((Y - f.eval (U ^ b)) ^ 2 * t) := by
    rw [hEq]
    refine ⟨c ^ 2 * t, S.mul_mem (S.pow_mem hc _) ht, ?_⟩
    rw [pow_add]
    ring
  have hcorr := (initial_shift' hj hY huS).add_higher hrest huS (Nat.add_lt_add_left hjlt w)
  have htarget : b * (D ^ 2 * B) ≤ w + b * j := by omega
  refine ⟨P, hP, ?_⟩
  dsimp only
  rw [htay]
  -- Si la sustitución inicial es cero sólo queda la corrección.
  by_cases hps : p.support.Nonempty
  · obtain ⟨m, hm, _, hmlead⟩ := initial_poly hrs hinv huS hb p hp hps
    have hlow : D ^ 2 * B ≤ m := by
      by_contra! hl
      exact (Polynomial.mem_support_iff.mp hm) (hvan m hl)
    have hdiff : b * m ≠ w + b * j := by
      intro heq
      apply hnd
      refine ⟨m - j, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases lt_or_gt_of_ne hdiff with hlt | hgt
    · have h := hmlead.add_higher (hcorr.scaled huS) huS hlt
      exact ⟨initial_ne_zero h hU htiny, (h.scaled huS).weaken huS (Nat.mul_le_mul_left b hlow)⟩
    · rw [add_comm (Polynomial.eval _ _)]
      have h := hcorr.add_higher (hmlead.scaled huS) huS hgt
      exact ⟨initial_ne_zero h hU htiny, (h.scaled huS).weaken huS htarget⟩
  · have hz0 : p.eval (U ^ b) = 0 := by
      simp [Polynomial.eval_eq_sum, Polynomial.sum, Finset.not_nonempty_iff_eq_empty.mp hps]
    rw [show (composed P f).eval (U ^ b) = 0 from hz0, zero_add]
    exact ⟨initial_ne_zero hcorr hU htiny, (hcorr.scaled huS).weaken huS htarget⟩

end Seam
