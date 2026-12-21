module

public import AI.MomentOrbit
public import AI.Span

/-! A Lambert increment can be transported through the truncated jet space. -/

@[expose] public section
open Kepler.Moving Seam Star
namespace SeamAI

section Jet
variable {K : Type} [Field K] {B : Subfield K} {S : Subring K}
  {X x c y : K} {N m d : ℕ} {κ : Type} {g : κ → K}
  {z z' a : Fin 2 → K}

/-- Truncate the geometric expansion by lifting the error by one power of x. -/
lemma moment_jet_lambert (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hg : ∀ i, g i ∈ S) (hm : 0 < m) (hc : c ∈ B) (hx : x = X^m*c)
    (hi : (1-x)⁻¹ ∈ S) (hn : 1-x ≠ 0) (hy : JetSpan B S X N g y) :
    JetSpan B S X N g (x/(1-x)*y) := by
  have hs := hy.mem hBS hX hg
  have hxs : x ∈ S := hx.symm ▸ S.mul_mem (S.pow_mem hX _) (hBS hc)
  have him : x/(1-x)*y ∈ S := by
    rw [div_eq_mul_inv]
    exact S.mul_mem (S.mul_mem hxs hi) hs
  have step (i : ℕ) (hle : i ≤ N) :
      JetSpan B S X N g (x^i * (x/(1-x)*y)) := by
    induction hle using Nat.decreasingInduction with
    | self =>
      apply JetSpan.of_scaled
      apply Scaled.weaken (i := m*N) _ hX (Nat.le_mul_of_pos_left _ hm)
      rw [hx, mul_pow, ← pow_mul, mul_assoc]
      rw [hx] at him
      exact ⟨_, S.mul_mem (S.pow_mem (hBS hc) _) him, rfl⟩
    | of_succ i _ ih =>
      have hw : JetSpan B S X N g (x^(i+1)*y) := by
        rw [hx, mul_pow, ← pow_mul, mul_comm (X^_), mul_assoc]
        exact (hy.shift hBS hX hg _).coe_mul hBS (B.pow_mem hc _)
      convert hw.add ih using 1
      rw [pow_succ]
      field_simp
      ring
  simpa only [pow_zero, one_mul] using step 0 (Nat.zero_le _)

/-- Lower the old-coordinate degree by replacing one factor at a time.
The correction uses only a scalar and a Lambert increment. -/
private lemma moment_jet_inverse (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hg : ∀ i, g i ∈ S) (hm : 0 < m) (hc : c ∈ B) (hx : x = X^m*c)
    (hi : (1-x)⁻¹ ∈ S) (hn : 1-x ≠ 0) (ha : ∀ j, a j ∈ B)
    (hstep : ∀ j, z' j = z j + a j * (x/(1-x)))
    (h : ∀ p q : ℕ, p+q ≤ d → JetSpan B S X N g ((z' 0)^p * (z' 1)^q)) :
    ∀ p q : ℕ, p+q ≤ d → JetSpan B S X N g ((z 0)^p * (z 1)^q) := by
  have one (j : Fin 2) (w : K) (hl : JetSpan B S X N g (z' j * w))
      (hw : JetSpan B S X N g w) : JetSpan B S X N g (z j * w) := by
    have hh := (moment_jet_lambert hBS hX hg hm hc hx hi hn hw).coe_mul hBS (ha j)
    rw [hstep] at hl
    simpa only [add_mul, mul_assoc, add_sub_cancel_right] using hl.sub hh
  have aux (u v p q : ℕ) (hle : u+v+p+q ≤ d) :
      JetSpan B S X N g (z 0^u * z 1^v * z' 0^p * z' 1^q) := by
    induction u generalizing v p q with
    | zero =>
      induction v generalizing p q with
      | zero => simpa only [pow_zero, one_mul] using h p q (by omega)
      | succ v ih =>
        have hz := one 1 _ (by convert ih p (q+1) (by omega) using 1; ring) (ih p q (by omega))
        convert hz using 1
        ring
    | succ u ih =>
      have hz := one 0 _ (by convert ih v (p+1) q (by omega) using 1; ring) (ih v p q (by omega))
      convert hz using 1
      ring
  intro p q hpq
  simpa only [pow_zero, mul_one] using aux p q 0 0 hpq

end Jet

variable {E : Subfield ℂ} [NumberField E] {α : E} {u : ℕ → ℕ}
  {s t A b : ℕ} {F : MvPolynomial (Fin 2) ℚ} {U : Ultrafilter ℕ}

theorem moment_return (h : MInput E α u s t A b F) (g : Frame U u)
    {L d N : ℕ} {κ : Type} {f : κ → H U E} (hf : ∀ i, f i ∈ S g E)
    (hjet : ∀ p q : ℕ, p+q ≤ d → JetSpan (subK g E) (S g E) (scale U α u (b^L)) N f
      ((morb U α u s t L 0)^p * (morb U α u s t L 1)^q)) :
    ∀ p q : ℕ, p+q ≤ d → JetSpan (subK g E) (S g E) (scale U α u (b^L)) N f
      ((morb U α u s t 0 0)^p * (morb U α u s t 0 1)^q) := by
  have hb0 : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) h.hb
  have aux (i : ℕ) (hi : i ≤ L) :
      ∀ p q : ℕ, p+q ≤ d → JetSpan (subK g E) (S g E) (scale U α u (b^L)) N f
        ((morb U α u s t i 0)^p * (morb U α u s t i 1)^q) := by
    induction hi using Nat.decreasingInduction with
    | self => exact hjet
    | of_succ i hi ih =>
      obtain ⟨c,hc,_,hx⟩ := grid_atom (L := L) (i := i) g h.ha h.hb h.hl (by omega)
      obtain ⟨hu,hn⟩ := morb_den_unit g h.ha1 i
      exact moment_jet_inverse (B := subK g E) (R_le_S g) (scale_S g h.ha1 _) hf
        (Nat.mul_pos (pow_pos (hb0.trans h.hab) _) (pow_pos hb0 _)) hc hx hu hn
        (momentCoeff_mem g h.hl s t i) (morb_step U α u s t i) ih
  exact aux 0 (Nat.zero_le _)

end SeamAI
