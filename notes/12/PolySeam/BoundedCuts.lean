module
public import PolySeam.Determinant
public import PolySeam.Bounds
public import PolySeam.Collect

@[expose] public section
/-! # Consecutive cuts with bounded nonvanishing factors -/
noncomputable section
namespace PolySeam
open Filter Topology Finset

/-- A positive prefactor between two constants can be included in the exponent.
No convergence of that prefactor is needed. -/
theorem bounded_cuts {J : ℕ} {b : ℝ} (hb : 1 < b)
    (E : ℕ → Fin J → ℕ) (A : ℕ → Fin J → ℝ) (L : ℕ → ℝ)
    {m : Fin J → ℝ} (hm : StrictAnti m)
    (hE : ∀ j, Tendsto (fun n => ((E n j : ℝ) - L n) / b^n) atTop (𝓝 (m j)))
    (hA : ∀ j, ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ A n j ∧ A n j ≤ C) :
    ∀ᶠ n in atTop, ∀ z : Fin J → ℝ, z ≠ 0 → ∃ i : Fin J,
      ∑ j, z j * (A (n+i.val) j / b^(E (n+i.val) j)) ≠ 0 := by
  have hb0 := zero_lt_one.trans hb
  have hs := tendsto_pow_atTop_atTop_of_one_lt hb
  have hlog (j : Fin J) : Tendsto (fun n => Real.log (A n j) / b^n) atTop (𝓝 0) := by
    obtain ⟨c,C,hc,h⟩ := hA j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x := Real.log c)).div_atTop hs)
      ((tendsto_const_nhds (x := Real.log C)).div_atTop hs) ?_ ?_
    · filter_upwards [h] with n hn
      exact div_le_div_of_nonneg_right (Real.log_le_log hc hn.1) (by positivity)
    · filter_upwards [h] with n hn
      exact div_le_div_of_nonneg_right (Real.log_le_log (hc.trans_le hn.1) hn.2) (by positivity)
  let F (n : ℕ) (i j : Fin J) := Real.log b * E (n+i.val) j - Real.log (A (n+i.val) j)
  let R (n : ℕ) (i : Fin J) := Real.log b * L (n+i.val)
  let w (i : Fin J) := Real.log b * b^i.val
  have hw : StrictMono w := fun _ _ h =>
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hb h) (Real.log_pos hb)
  have ht (i j : Fin J) : Tendsto (fun n => (F n i j - R n i) / b^n) atTop (𝓝 (w i * m j)) := by
    have h := (((hE j).const_mul (Real.log b)).sub (hlog j)).comp (tendsto_add_atTop_nat i.val)
    have h' := h.const_mul (b^i.val)
    rw [sub_zero, mul_left_comm, ← mul_assoc] at h'
    refine h'.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, F, R, pow_add]
    field_simp
    ring
  have hdet := exponential_det_limit F (fun _ _ _ => 1) R (fun n => b^n)
    hw hm hs ht (a := fun _ _ => 1) (fun _ _ => tendsto_const_nhds)
  have hk := hdet.eventually_ne (show (∏ _i : Fin J, (1 : ℝ)) ≠ 0 by simp)
  have hpos : ∀ᶠ n in atTop, ∀ i j : Fin J, 0 < A (n+i.val) j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨_,_,hc,h⟩ := hA j
    exact (tendsto_add_atTop_nat i.val).eventually (h.mono fun _ hn => hc.trans_le hn.1)
  filter_upwards [hk,hpos] with n hn hp
  have he (i j : Fin J) : 1 * Real.exp (-F n i j) = A (n+i.val) j / b^(E (n+i.val) j) := by
    rw [one_mul, show -F n i j = Real.log (A (n+i.val) j) - Real.log b * E (n+i.val) j
      by unfold F; ring, Real.exp_sub, Real.exp_log (hp i j), ← Real.rpow_def_of_pos hb0,
      Real.rpow_natCast]
  simp only [he] at hn
  intro z hz
  by_contra! hall
  apply hz
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero (left_ne_zero_of_mul hn)
  refine funext (Fintype.linearIndependent_iff.mp hli z ?_)
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.of_apply,
    smul_eq_mul, Pi.zero_apply]
  exact hall i

variable {ι : Type} [Fintype ι] {b : ℕ} (S : ι → Stream b)

def signedAmplitude (n : ℕ) (u : List (ι × ℤ)) : ℝ :=
  (-1 : ℝ)^u.length * amplitude S (realize S n u)

theorem signed_bounds (hb : 1 < b) (u : List (ι × ℤ)) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ signedAmplitude S n u ∧ signedAmplitude S n u ≤ C := by
  obtain ⟨c,hc,hl⟩ := amplitude_lower S hb u (fun _ => 1) (by simp)
  obtain ⟨C,_,hu⟩ := amplitude_upper S {u.map Prod.fst} (fun _ => 1) u.length
  refine ⟨c,C,hc,?_⟩
  filter_upwards [hl,realize_range S u] with n hn hr
  have hneg (v : List (ι × ℕ)) (h : ∀ x ∈ v, 0 < x.2) :
      (-1:ℝ)^v.length * amplitude S v = |amplitude S v| := by
    induction v with
    | nil => simp [amplitude]
    | cons x v ih =>
      have hb' : (1:ℝ) < b := by exact_mod_cast hb
      have hx := (S x.1).lower x.2 (h x List.mem_cons_self)
      have hle : (S x.1).u x.2 ≤ 0 :=
        hx.trans (sub_nonpos.mpr ((div_lt_one (zero_lt_one.trans hb')).mpr hb').le)
      rw [amp_cons, abs_mul, abs_of_nonpos hle, ← ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        List.length_cons, pow_succ]
      ring
  have h := hneg (realize S n u) (fun x hx => (hr x hx).1)
  rw [show (realize S n u).length = u.length by simp [realize]] at h
  rw [signedAmplitude,h]
  have h' := hu (realize S n u) (by simp [realize]) (by simp)
  simpa only [coeff,Int.cast_one,one_mul] using And.intro hn h'

end PolySeam
end
