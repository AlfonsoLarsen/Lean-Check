module
public import WindowCore

@[expose] public section

/-!
# Moving boundaries for arbitrary positive powers

The stream numbered `m` represents the powers of degree `m+1`.
Grouping the thresholds over `m+1` successive widths allows empty blocks.
-/

open Filter Topology Finset Seam Seam.Window Digital.Blocks
noncomputable section
namespace PowerSeam

private def a (m h : ℕ) : ℕ := threshold 10 (m+1) (by omega) h

private lemma a_upper (m h : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (he : x^(m+1) = (10:ℝ)^h) :
    x ≤ (a m h : ℝ) ∧ (a m h : ℝ) ≤ x + 1 := by
  constructor
  · apply (pow_le_pow_iff_left₀ hx (by positivity) (Nat.succ_ne_zero m)).mp
    rw [he]
    have hz : (10:ℕ)^h ≤ (a m h)^(m+1) :=
      (threshold_le_iff 10 (m+1) (by omega) h _).mp le_rfl
    exact_mod_cast hz
  · have h1 : (10:ℝ)^h ≤ (⌈x⌉₊:ℝ)^(m+1) := by
      rw [← he]
      exact pow_le_pow_left₀ hx (Nat.le_ceil x) _
    have h2 : a m h ≤ ⌈x⌉₊ :=
      (threshold_le_iff 10 (m+1) (by omega) h _).mpr (by exact_mod_cast h1)
    exact (Nat.cast_le.mpr h2).trans (Nat.ceil_lt_add_one hx).le


/-- Moving one full period multiplies the exact real threshold by ten.
The two inequalities below retain the effect of integer rounding. -/
private lemma a_block (m h : ℕ) :
    2 * a m h ≤ a m (h+(m+1)) ∧ a m (h+(m+1)) ≤ 10 * a m h := by
  let k := a m (h+(m+1))
  have hk : (10:ℕ)^(h+(m+1)) ≤ k^(m+1) :=
    (threshold_le_iff 10 (m+1) (by omega) (h+(m+1)) k).mp le_rfl
  have hk10 : 10 ≤ k := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le 10) (Nat.zero_le k) (Nat.succ_ne_zero m)).mp
    exact (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (by omega : m+1 ≤ h+(m+1))).trans hk
  constructor
  · have hsmall : a m h ≤ k/2 := by
      apply (threshold_le_iff 10 (m+1) (by omega) h (k/2)).mpr
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (10:ℕ)^(m+1))
      rw [← pow_add, ← mul_pow]
      exact hk.trans (Nat.pow_le_pow_left (by omega : k ≤ k/2 * 10) _)
    change 2 * a m h ≤ k
    omega
  · apply (threshold_le_iff 10 (m+1) (by omega) (h+(m+1)) (10 * a m h)).mpr
    rw [pow_add, mul_pow, mul_comm ((10:ℕ)^h)]
    exact Nat.mul_le_mul_left _ ((threshold_le_iff 10 (m+1) (by omega) h (a m h)).mp le_rfl)

private lemma a_sum (m h : ℕ) :
    ∑ j ∈ range h, a m j ≤ (10 * (m+1)) * a m h := by
  have ha : Monotone (a m) := threshold_mono 10 (m+1) (by norm_num) (by omega)
  have hs : 2 * (∑ j ∈ range h, a m j) ≤ ∑ j ∈ range (m+1+h), a m j := by
    rw [mul_sum, sum_range_add]
    apply le_trans _ (Nat.le_add_left _ _)
    apply sum_le_sum
    intro j _
    rw [Nat.add_comm (m+1) j]
    exact (a_block m j).1
  have ht : (∑ j ∈ range (m+1), a m (h+j)) ≤ (m+1) * (10 * a m h) := by
    calc
      _ ≤ ∑ _j ∈ range (m+1), 10 * a m h := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        exact (ha (show h+j ≤ h+(m+1) by omega)).trans (a_block m h).2
      _ = _ := by simp
  rw [Nat.add_comm (m+1) h, sum_range_add] at hs
  rw [show 10 * (m+1) * a m h = (m+1) * (10 * a m h) by ring]
  omega

theorem len_mono (m : ℕ) : Monotone (len m) := by
  apply monotone_nat_of_le_succ
  intro h
  change width (a m) h ≤ width (a m) (h+1)
  rw [width_succ]
  exact Nat.le_add_right _ _

private lemma len_bounds (m h : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (he : x^(m+1) = (10:ℝ)^h) :
    ((h:ℝ)-10*((m:ℝ)+1))*x ≤ (len m h : ℝ) ∧ (len m h : ℝ) ≤ h*(x+1) := by
  have ha : Monotone (a m) := threshold_mono 10 (m+1) (by norm_num) (by omega)
  have hs := a_sum m h
  have hh : len m h + ∑ j ∈ range h, a m j = h * a m h := width_add_sum (a m) ha h
  have hu : (len m h : ℝ) ≤ (h:ℝ) * a m h := by
    exact_mod_cast (show len m h ≤ h * a m h by omega)
  have hl : (h:ℝ) * (a m h:ℝ) ≤ (len m h:ℝ) + 10*((m:ℝ)+1) * a m h := by
    exact_mod_cast (show h * a m h ≤ len m h + 10*(m+1) * a m h by omega)
  obtain ⟨hlo,hhi⟩ := a_upper m h x hx he
  constructor
  · by_cases hz : (h:ℝ) < 10*((m:ℝ)+1)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx) (by positivity)
    · exact (mul_le_mul_of_nonneg_left hlo
        (by linarith : 0 ≤ (h:ℝ)-10*((m:ℝ)+1))).trans (by linarith)
  · exact hu.trans (mul_le_mul_of_nonneg_left hhi (by positivity))

private lemma len_limit (m : ℕ) (h : ℕ → ℕ) (d b x : ℝ) (hx : 0 ≤ x)
    (hw : ∀ᶠ N : ℕ in atTop, (h N:ℝ) = d * N + b ∧
      ((10:ℝ)^N*x)^(m+1) = (10:ℝ)^h N) :
    Tendsto (fun N : ℕ => (len m (h N) : ℝ) / scale N) atTop (𝓝 (d*x)) := by
  have hl : Tendsto (fun N : ℕ => (d+(b-10*((m:ℝ)+1))/N)*x) atTop (𝓝 (d*x)) := by
    simpa using ((tendsto_natCast_atTop_atTop.const_div_atTop (b-10*((m:ℝ)+1))).const_add d).mul_const x
  have hu : Tendsto (fun N : ℕ => (d+b/N)*(x+1/(10:ℝ)^N)) atTop (𝓝 (d*x)) := by
    have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 10 by norm_num)
    simpa using ((tendsto_natCast_atTop_atTop.const_div_atTop b).const_add d).mul
      ((hp.const_div_atTop 1).const_add x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hw, eventually_gt_atTop 0] with N hN hp
    have hb := (len_bounds m (h N) (10^N*x) (by positivity) hN.2).1
    rw [hN.1] at hb
    apply (le_div_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mpr
    simp only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    convert hb using 1
    field_simp
    ring
  · filter_upwards [hw, eventually_gt_atTop 0] with N hN hp
    have hb := (len_bounds m (h N) (10^N*x) (by positivity) hN.2).2
    rw [hN.1] at hb
    apply (div_le_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mpr
    simp only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    convert hb using 1
    field_simp

private lemma shift_z (j : ℤ) :
    ∀ᶠ N : ℕ in atTop, (((N:ℤ)+j).toNat : ℝ) = (N:ℝ)+j ∧
      (10:ℝ)^N * 10^j = 10^((N:ℤ)+j).toNat := by
  filter_upwards [eventually_ge_atTop (-j).toNat] with N hN
  have ht : (((N:ℤ)+j).toNat : ℤ) = (N:ℤ)+j := Int.toNat_of_nonneg (by omega)
  constructor
  · exact_mod_cast ht
  · rw [← zpow_natCast (10:ℝ) N, ← zpow_add₀ (by norm_num), ← ht, zpow_natCast, Int.toNat_natCast]


/-- Normalised boundary position in any fixed residue and integer shift. -/
theorem len_lim_z (m a : ℕ) (x : ℝ) (hx : 0 < x)
    (he : x^(m+1) = (10:ℝ)^a) (j : ℤ) :
    Tendsto (fun n : ℕ => (len m ((m+1)*shift n j + a) : ℝ) / scale n)
      atTop (𝓝 (((m:ℝ)+1) * x * (10:ℝ)^j)) := by
  rw [mul_assoc]
  apply len_limit m (fun n => (m+1)*shift n j + a) ((m:ℝ)+1)
    (((m:ℝ)+1)*j + a) _ (by positivity)
  filter_upwards [shift_z j] with n hn
  unfold shift
  constructor
  · push_cast
    rw [hn.1]
    ring
  · rw [mul_left_comm, hn.2, mul_pow, he, ← pow_mul, mul_comm _ (m+1), pow_add, mul_comm]

/-- A fixed residue gives one positive limiting direction or vanishes. -/
theorem residue_slot (m a : ℕ) (x : ℝ) (hx : 0 < x)
    (he : x^(m+1) = (10:ℝ)^a) (N h : ℕ → ℕ) (hN : Tendsto N U atTop)
    (K : ℝ) (hbd : ∀ᶠ k in U, (len m ((m+1)*h k+a) : ℝ) / scale (N k) ≤ K) :
    Tendsto (fun k => (len m ((m+1)*h k+a) : ℝ) / scale (N k)) U (𝓝 0) ∨
    ∃ j : ℤ, Tendsto (fun k => (len m ((m+1)*h k+a) : ℝ) / scale (N k)) U
      (𝓝 (((m:ℝ)+1)*x*(10:ℝ)^j)) ∧ ∀ᶠ k in U, h k = shift (N k) j := by
  exact one_slot N h (fun n => len m ((m+1)*n+a)) hN
    (by
      intro i j hij
      have hmul := Nat.mul_le_mul_left (m+1) hij
      exact len_mono m (show (m+1)*i+a ≤ (m+1)*j+a by omega))
    (((m:ℝ)+1)*x) K (by positivity) (len_lim_z m a x hx he) hbd

end PowerSeam
end
#print axioms PowerSeam.len_mono
#print axioms PowerSeam.len_lim_z
#print axioms PowerSeam.residue_slot
