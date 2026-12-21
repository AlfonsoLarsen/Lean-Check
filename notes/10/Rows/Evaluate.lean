module
public import Rows.Window
public import Rows.Relation
public import Rows.Grid
public import Rows.Series
public import Rows.Lift

/-! Evaluating the truncated expansion in the normalized relation. -/
@[expose] public section
open Seam SeamAI Kepler.Moving Filter Topology
namespace RowAI
noncomputable section

variable {E : Subfield ℂ} [NumberField E] {U : Ultrafilter ℕ} {u : ℕ → ℕ}
    {α : E} {ι σ : Type} [Fintype ι] [Fintype σ]

lemma restore_scale (g : Frame U u) (ha : α ≠ 0) {d N : ℕ} (hd : 0 < d)
    {x : H U E} (h : Scaled (S g E) (scale U α u d) (N*d) x) :
    Scaled (S g E) (scale U α u 1) N x := by
  obtain ⟨c,hc,hc0,he⟩ := grid_scale g ha Nat.one_pos hd
  rw [one_mul] at he
  obtain ⟨v,hv,hx⟩ := h
  refine ⟨(c⁻¹)^N * v, (S g E).mul_mem
    ((S g E).pow_mem (R_le_S g ((subK g E).inv_mem hc)) _) hv, ?_⟩
  rw [hx, he, mul_pow, ← pow_mul, Nat.mul_comm d N, inv_pow, mul_assoc,
    ← mul_assoc (c^N), mul_inv_cancel₀ (pow_ne_zero _ hc0), one_mul]

set_option maxHeartbeats 1600000 in
theorem evaluated_relation (R : Ratio) (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i) (p : σ → ι →₀ ℕ)
    (b : σ → subK g E) (μ ν : σ) (hbν : b ν ≠ 0)
    (hrel : ∀ n : ℕ, ∀ᶠ j in atTop, Scaled (S g E) (scale U α u 1) n
      (∑ i, (b i : H U E) * rowMono U α u s (p i) j))
    (L M : ℕ)
    (hdet : ∀ v : ℕ → ℕ, (∀ j, 2 ≤ v j) →
      ∃ w, w < R.p^M ∧ ¬ R.q^M ∣ w ∧ logSum R α s (p ν) (p μ) M (fun j => α^(v j)) w ≠ 0) :
    ∃ P : σ → Polynomial (subK g E), P μ = 1 ∧
      (∃ w, w < R.p^M ∧ ¬ R.q^M ∣ w ∧ ∃ i, b i ≠ 0 ∧ (P i).coeff w ≠ 0) ∧
      ∀ r < R.p^L * R.p^M, Scaled (S g E) (scale U α u (R.q^(L+M))) r
        (∑ i, (b i : H U E) * (rowMono U α u s (p i) L / rowMono U α u s (p μ) L *
          (P i).eval₂ (subK g E).subtype (scale U α u (R.q^(L+M)) ^ (R.p^L)))) := by
  classical
  let := signs_charZero U E
  let a : subK g E := ⟨_, rowZ_const g α⟩
  have haeq : (a : H U E) = Seam.mk U (fun _ => α) := rfl
  have hne : a ≠ 0 := by
    intro h
    have he : Seam.mk U (fun _ => α) = Seam.mk U (fun _ => (0 : E)) :=
      congrArg (subK g E).subtype h
    obtain ⟨_,hk⟩ := (mk_eq.mp he).exists
    exact ha hk
  obtain ⟨c,hc⟩ := row_grid R g ha hl L M
  choose P hzero hdiv hdetect hdiag using fun i => row_series R hne s hs (p i) (p μ) M c
  refine ⟨P,hdiag μ rfl,?_,?_⟩
  · obtain ⟨w,hw,hd,hn⟩ := hdetect ν
      (lift_logSum R g α a haeq s (p ν) (p μ) M L c _ hc hdet hp)
    exact ⟨w,hw,hd,ν,hbν,hn⟩
  intro r hr
  rw [← pow_add] at hr
  have hw : (r:ℝ) / (↑(R.q^(L+M) : ℕ) : ℝ) < ((R.p:ℝ)/R.q)^(L+M) := by
    rw [div_pow, Nat.cast_pow]
    have := R.qpos
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hr)
  have h := row_settled R g ha ha1 hp hl s hs p b hrel (pow_pos R.qpos _) hw
  have hmain := scMul h (rowMono_unit g ha1 hp s hs (p μ) (L+M)).2.2
  simp only [Finset.sum_mul, mul_assoc] at hmain
  simp only [← div_eq_mul_inv] at hmain
  let t := scale U α u (R.q^(L+M))
  have hdiff : Scaled (S g E) t r
      ((∑ i, (b i : H U E) * (rowMono U α u s (p i) (L+M) / rowMono U α u s (p μ) (L+M))) -
       (∑ i, (b i : H U E) * (rowMono U α u s (p i) L / rowMono U α u s (p μ) L *
         (P i).eval₂ (subK g E).subtype (t ^ (R.p^L))))) := by
    rw [← Finset.sum_sub_distrib]
    apply index_scaled_sum
    intro i _
    rw [← mul_sub, mul_comm]
    have hh := row_window R g ha ha1 hp s hs (p i) (p μ) L M c hc a haeq (P i) (hdiv i)
    exact scMul (hh.weaken (scale_S g ha1 _) hr.le) (R_le_S g (b i).property)
  have hh := scAdd hmain (scNeg hdiff)
  rw [← sub_eq_add_neg, sub_sub_cancel] at hh
  exact hh

end
end RowAI
