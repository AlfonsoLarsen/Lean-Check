module

public import AI.ManyOrbit
public import AI.FreeSet

/-! A finite shift of Lambert prefixes does not change the free residual coordinates. -/

@[expose] public section
namespace SeamAI
open Seam Kepler.Moving Star MvPolynomial Filter Topology

variable {ι : Type}

private lemma freeSet_close {K : Type} [Field K] {B : Subfield K} {S : Subring K}
    {X : K} {z z' : ι → K} (hBS : B.toSubring ≤ S) (hst : Star.Stable S X)
    (hz : ∀ i, z i ∈ S) (hz' : ∀ i, z' i ∈ S)
    (hd : ∀ i, Scaled S X 1 (z i - z' i)) (hf : FreeSet B S z') :
    FreeSet B S z := by
  have aux (p : MvPolynomial ι B) :
      aeval z p ∈ S ∧ Scaled S X 1 (aeval z p - aeval z' p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, aeval_C, sub_self]
      exact ⟨hBS c.property, scZero ..⟩
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact ⟨S.add_mem hp.1 hq.1, scAdd hp.2 hq.2⟩
    | mul_X p i hp =>
      rw [map_mul, map_mul, aeval_X, aeval_X]
      refine ⟨S.mul_mem hp.1 (hz i), ?_⟩
      convert scAdd (scMul hp.2 (hz' i)) (scMul (hd i) hp.1) using 1
      ring
  intro p hp
  exact hst.unit (aux p).2 (hf p hp).2 (hf p hp).1

variable {E : Subfield ℂ} [NumberField E] {α : E} {U : Ultrafilter ℕ} {u : ℕ → ℕ}

private lemma many_jump (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (s : ι → ℕ) (j : ℕ) (i : ι) :
    Scaled (S g E) (scale U α u 2) 1 (manyZ U α u s (j+1) i - manyZ U α u s j i) := by
  let Y := row α u (fun k => (u k : E) ^ (s i))
  let x := fun k => α ^ (u k / 2)
  have eq : manyZ U α u s (j+1) i - manyZ U α u s j i = Seam.mk U (fun k => Y (k+j)) := by
    unfold manyZ
    rw [← map_sub]
    apply congrArg (Seam.mk U)
    funext k
    rw [Pi.sub_apply, ← Nat.add_assoc, momPref_step, add_sub_cancel_left]
    rfl
  rw [eq]
  let l := Real.log ‖(α:ℂ)‖
  have hn : l < 0 := Real.log_neg (norm_pos_alpha ha) ha1
  obtain ⟨C, hC, hb⟩ := (mom_light (E := E) g.mono (s i)).major g.mono g.pos ha ha1
    (d := l / 2) (show l < l / 2 by linarith)
  refine ⟨Seam.mk U (fun k => Y (k+j) / x k), (mem_S _).mpr (slow_const g C ?_), ?_⟩
  · refine Eventually.of_forall fun k => ?_
    rw [Subfield.coe_div, norm_div, show x k = _ from rfl, val_pow, norm_pow]
    apply (div_le_iff₀ (pow_pos (norm_pos_alpha ha) _)).mpr
    apply (hb (k+j)).trans
    apply mul_le_mul_of_nonneg_left _ hC
    conv_rhs => rw [← Real.exp_log (norm_pos_alpha ha)]
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp]
    have he : (↑(u k / 2 : ℕ) : ℝ) * 2 ≤ u (k+j) := by
      exact_mod_cast (Nat.div_mul_le_self (u k) 2).trans (g.mono.monotone (Nat.le_add_right k j))
    change (u (k+j) : ℝ) * (l / 2) ≤ (↑(u k / 2 : ℕ) : ℝ) * l
    linarith only [mul_le_mul_of_nonpos_right he hn.le]
  · rw [pow_one, scale, ← map_mul]
    apply congrArg (Seam.mk U)
    funext k
    exact (mul_div_cancel₀ _ (pow_ne_zero _ ha)).symm

/-- A common shift of every coordinate preserves freeness over the full
coefficient field of sublinear height. No ratio limit is needed here. -/
theorem freeSet_transfer (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (s : ι → ℕ) (L : ℕ) (hf : FreeSet (subK g E) (S g E) (manyZ U α u s L)) :
    FreeSet (subK g E) (S g E) (manyZ U α u s 0) := by
  induction L with
  | zero => exact hf
  | succ L ih =>
    apply ih
    apply freeSet_close (R_le_S g) (stable_scale g ha ha1 (d := 2) (by decide))
      (many_mem g ha ha1 s L) (many_mem g ha ha1 s (L+1)) _ hf
    intro i
    simpa only [neg_sub] using scNeg (many_jump g ha ha1 s L i)

end SeamAI
