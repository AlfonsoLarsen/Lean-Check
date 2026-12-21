module
public import Rows.Mono
public import Rows.CompOrbit

/-! Evaluation on a finite window of columns. The two polynomials describe
the exact change of a prefix monomial. The constant term of the common
denominator is one, so division preserves the order of approximation. -/

@[expose] public section
open Polynomial Kepler.Moving Seam Star SeamAI
namespace RowAI
noncomputable section

variable {ι : Type} [Fintype ι] {K : Type} [Field K] {B : Subfield K}
    {T : Subring K} {z : K}

private lemma window_mask (a b : B) (x : K) (i t : ℕ) :
    rowMask (a : K) i ((b : K) * x^t) =
      (linPoly ((b/a)^i) (i*t)).eval₂ B.subtype x *
      (linPoly ((a*b)^i) (i*t)).eval₂ B.subtype x /
      ((linPoly (b^i) (i*t)).eval₂ B.subtype x)^2 := by
  have h (v : B) : (linPoly (v^i) (i*t)).eval₂ B.subtype x =
      1 - ((v : K) * x^t)^i := by
    rw [linPoly, eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X_pow, map_pow,
      Subfield.subtype_apply, Nat.mul_comm i t, pow_mul, mul_pow]
  rw [h, h, h, Subfield.coe_div, Subfield.coe_mul, rowMask, div_mul_eq_mul_div, mul_assoc]

private lemma window_constant (R : Ratio) (a : K) (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (ν μ : ι →₀ ℕ) (M : ℕ) (c : ℕ → K) :
    constantCoeff (rowDen R s ν M c * rowNum R a s μ M c) = 1 := by
  have hx : constantCoeff (X : Polynomial K) = 0 := coeff_X_zero
  have h (v : K) (i : ι) (j : ℕ) :
      constantCoeff (linPoly v (s i * tick R M j)) = 1 := by
    have ht : 0 < s i * tick R M j := Nat.mul_pos (hs i) (Nat.mul_pos (pow_pos R.ppos _) (pow_pos R.qpos _))
    rw [linPoly, map_sub, map_one, map_mul, map_pow, hx, zero_pow ht.ne', mul_zero, sub_zero]
  simp only [rowDen, rowNum, map_mul, map_prod, map_pow, h, one_pow, one_mul,
    Finset.prod_const_one]

private lemma window_scaled (hBT : B.toSubring ≤ T) (hz : z ∈ T)
    (m n : ℕ) {F : Polynomial B} (hf : X^n ∣ F) :
    Scaled T z (m*n) (F.eval₂ B.subtype (z^m)) := by
  obtain ⟨Q,rfl⟩ := hf
  refine ⟨Q.eval₂ B.subtype (z^m), ?_, ?_⟩
  · rw [← eval_map]
    refine Kepler.Moving.eval_mem_subring _ (fun i => ?_) (T.pow_mem hz _)
    rw [coeff_map]
    exact hBT (Q.coeff i).property
  · rw [eval₂_mul, eval₂_X_pow, pow_mul]

private lemma window_unit (hBT : B.toSubring ≤ T) (hz : z ∈ T)
    (hst : Stable T z) {m : ℕ} (hm : 0 < m) {D : Polynomial B}
    (hd : constantCoeff D = 1) :
    D.eval₂ B.subtype (z^m) ≠ 0 ∧ (D.eval₂ B.subtype (z^m))⁻¹ ∈ T := by
  have hdiv : X^1 ∣ D - 1 := by
    rw [pow_one, X_dvd_iff]
    change constantCoeff (D - 1) = 0
    rw [map_sub, hd, map_one, sub_self]
  have h := window_scaled hBT hz m 1 hdiv
  rw [mul_one, eval₂_sub, eval₂_one] at h
  exact hst.unit (h.weaken hz hm) (by simp) one_ne_zero

private lemma window_divide {p q a b c d w : K} {n : ℕ} (hpq : p / q ∈ T)
    (hbd : b*d ≠ 0) (hi : (b*d)⁻¹ ∈ T)
    (h : Scaled T z n (a*c - w*(b*d))) :
    Scaled T z n (p*(a/b)/(q*(d/c)) - p/q*w) := by
  have he : p*(a/b)/(q*(d/c)) - p/q*w =
      (a*c - w*(b*d)) * (b*d)⁻¹ * (p/q) := by
    calc
      _ = (a*c/(b*d) - w) * (p/q) := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ring
      _ = _ := by rw [div_sub' hbd, mul_comm (b*d) w, div_eq_mul_inv]
  rw [he]
  exact scMul (scMul h hi) hpq

variable {E : Subfield ℂ} {α : E} {u : ℕ → ℕ} {U : Ultrafilter ℕ}

private lemma window_exact (R : Ratio) {F : Subfield (H U E)}
    (s : ι → ℕ) (ν : ι →₀ ℕ) (L M : ℕ) (c : ℕ → F) (x : H U E)
    (hc : ∀ j < M, atom U α u (L+j) = (c j : H U E) * x ^ tick R M j)
    (a : F) (haeq : (a : H U E) = Seam.mk U (fun _ => α)) :
    rowMono U α u s ν (L+M) = rowMono U α u s ν L *
      ((rowNum R a s ν M c).eval₂ F.subtype x / (rowDen R s ν M c).eval₂ F.subtype x) := by
  have step (j : ℕ) : rowMono U α u s ν (j+1) = rowMono U α u s ν j *
      ∏ i, rowMask (Seam.mk U (fun _ => α)) (s i) (atom U α u j) ^ ν i := by
    change (∏ i, rowZ U α u s (j+1) i ^ ν i) = (∏ i, rowZ U α u s j i ^ ν i) * _
    simp only [rowZ_step, mul_pow, Finset.prod_mul_distrib]
  have telescope (N : ℕ) : rowMono U α u s ν (L+N) = rowMono U α u s ν L *
      ∏ j ∈ Finset.range N, ∏ i,
        rowMask (Seam.mk U (fun _ => α)) (s i) (atom U α u (L+j)) ^ ν i := by
    induction N with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc, step, ih, Finset.prod_range_succ, mul_assoc]
  rw [telescope]
  apply congrArg (fun w : H U E => rowMono U α u s ν L * w)
  simp only [rowNum, rowDen, eval₂_finsetProd, eval₂_pow, eval₂_mul,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun i _ => ?_
  rw [← div_pow, hc j (Finset.mem_range.mp hj), ← haeq, window_mask]

variable [NumberField E]

/-- A polynomial approximation of the formal quotient modulo X^(R.p^M) gives
an approximation of the prefix quotient at order R.p^(L+M) in the finer scale. -/
theorem row_window (R : Ratio) (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hp : ∀ k, 2 ≤ u k) (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (ν μ : ι →₀ ℕ) (L M : ℕ) (c : ℕ → subK g E)
    (hc : ∀ j < M, atom U α u (L+j) = (c j : H U E) *
      (scale U α u (R.q^(L+M)) ^ (R.p^L)) ^ tick R M j)
    (a : subK g E) (haeq : (a : H U E) = Seam.mk U (fun _ => α))
    (P : Polynomial (subK g E))
    (hdiv : X^(R.p^M) ∣ (rowNum R a s ν M c * rowDen R s μ M c -
      P * (rowDen R s ν M c * rowNum R a s μ M c))) :
    Scaled (S g E) (scale U α u (R.q^(L+M))) (R.p^(L+M))
      (rowMono U α u s ν (L+M) / rowMono U α u s μ (L+M) -
       rowMono U α u s ν L / rowMono U α u s μ L *
         P.eval₂ (subK g E).subtype (scale U α u (R.q^(L+M)) ^ (R.p^L))) := by
  have hBS : (subK g E).toSubring ≤ S g E := R_le_S g
  have hz := scale_S g ha1 (R.q^(L+M))
  have hst := stable_scale g ha ha1 (d:=R.q^(L+M)) (pow_pos R.qpos _)
  have h := window_scaled hBS hz (R.p^L) (R.p^M) hdiv
  simp only [eval₂_sub, eval₂_mul] at h
  have hd := window_unit hBS hz hst (m:=R.p^L) (pow_pos R.ppos _)
    (window_constant R a s hs ν μ M c)
  simp only [eval₂_mul] at hd
  have hpq : rowMono U α u s ν L / rowMono U α u s μ L ∈ S g E := by
    rw [div_eq_mul_inv]
    exact (S g E).mul_mem (rowMono_unit g ha1 hp s hs ν L).1
      (rowMono_unit g ha1 hp s hs μ L).2.2
  rw [window_exact R s ν L M c _ hc a haeq, window_exact R s μ L M c _ hc a haeq,
    pow_add R.p L M]
  exact window_divide hpq hd.1 hd.2 h

end
end RowAI
