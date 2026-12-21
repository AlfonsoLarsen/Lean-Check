module
public import Core

@[expose] public section


/-!
# Moving decimal boundaries

The exact digit count differs from width times the real threshold by a
controlled endpoint correction.  We use the same estimate for both streams.
-/
open Filter Topology Finset
noncomputable section
namespace Seam
open Digital.Blocks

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

private lemma a_step (m : ℕ) (hm : m ≤ 1) (h : ℕ) :
    3 * a m h ≤ 2 * a m (h+1) := by
  obtain ⟨x,hx,he⟩ : ∃ x : ℝ, 0 ≤ x ∧ x^(m+1) = (10:ℝ)^h := by
    rcases Nat.eq_zero_or_pos m with h0|h1
    · subst m
      exact ⟨10^h, by positivity, pow_one _⟩
    · have : m = 1 := by omega
      subst m
      exact ⟨Real.sqrt (10^h), by positivity, Real.sq_sqrt (by positivity)⟩
  have ho : 1 ≤ x := by
    apply (pow_le_pow_iff_left₀ zero_le_one hx (Nat.succ_ne_zero m)).mp
    rw [he, one_pow]
    exact one_le_pow₀ (by norm_num)
  have hu := (a_upper m h x hx he).2
  have he' : (10:ℝ)^(h+1) ≤ (a m (h+1):ℝ)^(m+1) := by
    have hz : (10:ℕ)^(h+1) ≤ (a m (h+1))^(m+1) :=
      (threshold_le_iff 10 (m+1) (by omega) (h+1) _).mp le_rfl
    exact_mod_cast hz
  have hl : 3*x ≤ (a m (h+1):ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (Nat.succ_ne_zero m)).mp
    apply le_trans _ he'
    rw [mul_pow, he, pow_succ (10:ℝ) h, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    interval_cases m <;> norm_num
  have hh : 3 * (a m h : ℝ) ≤ 2 * (a m (h+1) : ℝ) := by linarith
  exact_mod_cast hh

theorem len_strict (m : ℕ) (hm : m ≤ 1) : StrictMono (len m) := by
  apply strictMono_nat_of_lt_succ
  intro h
  have h1 := a_step m hm h
  have h2 : 0 < a m h := threshold_pos 10 (m+1) (by norm_num) (by omega) h
  change width (a m) h < width (a m) (h+1)
  rw [width_succ]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (by omega))

private lemma len_bounds (m : ℕ) (hm : m ≤ 1) (h : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (he : x^(m+1) = (10:ℝ)^h) :
    ((h:ℝ)-2)*x ≤ (len m h : ℝ) ∧ (len m h : ℝ) ≤ h*(x+1) := by
  have ha : Monotone (a m) := threshold_mono 10 (m+1) (by norm_num) (by omega)
  have hs : ∑ j ∈ range h, a m j ≤ 2 * a m h := by
    clear he
    induction h with
    | zero => simp
    | succ h ih =>
      rw [sum_range_succ]
      have ht := a_step m hm h
      omega
  have hh : len m h + ∑ j ∈ range h, a m j = h * a m h := width_add_sum (a m) ha h
  have hu : (len m h : ℝ) ≤ (h:ℝ) * a m h := by
    exact_mod_cast (show len m h ≤ h * a m h by omega)
  have hl : (h:ℝ) * (a m h:ℝ) ≤ (len m h:ℝ) + 2 * a m h := by
    exact_mod_cast (show h * a m h ≤ len m h + 2 * a m h by omega)
  obtain ⟨hlo,hhi⟩ := a_upper m h x hx he
  constructor
  · by_cases hz : (h:ℝ) < 2
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx) (by positivity)
    · exact (mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ (h:ℝ)-2)).trans (by linarith)
  · exact hu.trans (mul_le_mul_of_nonneg_left hhi (by positivity))

private lemma len_limit (m : ℕ) (hm : m ≤ 1) (h : ℕ → ℕ) (d b x : ℝ) (hx : 0 ≤ x)
    (hw : ∀ᶠ N : ℕ in atTop, (h N:ℝ) = d * N + b ∧
      ((10:ℝ)^N*x)^(m+1) = (10:ℝ)^h N) :
    Tendsto (fun N : ℕ => (len m (h N) : ℝ) / scale N) atTop (𝓝 (d*x)) := by
  have hl : Tendsto (fun N : ℕ => (d+(b-2)/N)*x) atTop (𝓝 (d*x)) := by
    simpa using ((tendsto_natCast_atTop_atTop.const_div_atTop (b-2)).const_add d).mul_const x
  have hu : Tendsto (fun N : ℕ => (d+b/N)*(x+1/(10:ℝ)^N)) atTop (𝓝 (d*x)) := by
    have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 10 by norm_num)
    simpa using ((tendsto_natCast_atTop_atTop.const_div_atTop b).const_add d).mul
      ((hp.const_div_atTop 1).const_add x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hw, eventually_gt_atTop 0] with N hN hp
    have hb := (len_bounds m hm (h N) (10^N*x) (by positivity) hN.2).1
    rw [hN.1] at hb
    apply (le_div_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mpr
    simp only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    convert hb using 1
    field_simp
    ring
  · filter_upwards [hw, eventually_gt_atTop 0] with N hN hp
    have hb := (len_bounds m hm (h N) (10^N*x) (by positivity) hN.2).2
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

theorem len0_lim_z (j : ℤ) :
    Tendsto (fun N : ℕ => (len 0 ((N:ℤ)+j).toNat : ℝ) / scale N) atTop
      (𝓝 ((10:ℝ)^j)) := by
  rw [← one_mul ((10:ℝ)^j)]
  apply len_limit 0 (by decide) (fun N => ((N:ℤ)+j).toNat) 1 (j:ℝ) _ (by positivity)
  filter_upwards [shift_z j] with N hN
  simpa using hN

theorem len1even_lim_z (j : ℤ) :
    Tendsto (fun N : ℕ => (len 1 (2*((N:ℤ)+j).toNat) : ℝ) / scale N) atTop
      (𝓝 (2*(10:ℝ)^j)) := by
  apply len_limit 1 (by decide) (fun N => 2*((N:ℤ)+j).toNat) 2 (2*j) _ (by positivity)
  filter_upwards [shift_z j] with N hN
  constructor
  · push_cast
    rw [hN.1]; ring
  · rw [hN.2, ← pow_mul, mul_comm]

theorem len1odd_lim_z (j : ℤ) :
    Tendsto (fun N : ℕ => (len 1 (2*((N:ℤ)+j).toNat+1) : ℝ) / scale N) atTop
      (𝓝 (2*Real.sqrt 10*(10:ℝ)^j)) := by
  rw [mul_assoc]
  apply len_limit 1 (by decide) (fun N => 2*((N:ℤ)+j).toNat+1) 2 (2*j+1) _ (by positivity)
  filter_upwards [shift_z j] with N hN
  constructor
  · push_cast
    rw [hN.1]; ring
  · rw [mul_left_comm, hN.2, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul,
      pow_succ, mul_comm, mul_comm _ 2]

theorem len0_lim (j : ℕ) :
    Tendsto (fun N : ℕ => (len 0 (N+j) : ℝ) / scale N) atTop (𝓝 ((10:ℝ)^j)) := by
  simpa only [← Int.natCast_add, Int.toNat_natCast, zpow_natCast] using len0_lim_z (j:ℤ)

theorem len1even_lim (j : ℕ) :
    Tendsto (fun N : ℕ => (len 1 (2*(N+j)) : ℝ) / scale N) atTop (𝓝 (2*(10:ℝ)^j)) := by
  simpa only [← Int.natCast_add, Int.toNat_natCast, zpow_natCast] using len1even_lim_z (j:ℤ)

theorem len1odd_lim (j : ℕ) :
    Tendsto (fun N : ℕ => (len 1 (2*(N+j)+1) : ℝ) / scale N) atTop
      (𝓝 (2*Real.sqrt 10*(10:ℝ)^j)) := by
  simpa only [← Int.natCast_add, Int.toNat_natCast, zpow_natCast] using len1odd_lim_z (j:ℤ)

theorem target_lim (t : ℕ × ℕ) :
    Tendsto (fun N : ℕ => (target N t : ℝ) / scale N) atTop
      (𝓝 ((∑ i : Fin t.1, (10:ℝ)^i.val) +
        (∑ i : Fin t.2, 2*Real.sqrt 10*(10:ℝ)^i.val))) := by
  simp only [target, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
  exact (tendsto_finsetSum _ (fun i _ => len0_lim i.val)).add
    (tendsto_finsetSum _ (fun i _ => len1odd_lim i.val))

theorem target_bound (t : ℕ × ℕ) :
    ∃ M : ℕ, ∀ᶠ N : ℕ in atTop, target N t ≤ M * scale N := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((∑ i : Fin t.1, (10:ℝ)^i.val) +
        (∑ i : Fin t.2, 2*Real.sqrt 10*(10:ℝ)^i.val))
  refine ⟨M, ?_⟩
  filter_upwards [(target_lim t).eventually_lt_const hM, eventually_gt_atTop 0] with N hN hp
  have hh := (div_lt_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mp hN
  exact_mod_cast hh.le

theorem width_huge (m : ℕ) (hm : m ≤ 1) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, M * scale N ≤ len m (4*N) := by
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 10 by norm_num)).eventually (eventually_gt_atTop (M:ℝ))).exists
  rcases Nat.eq_zero_or_pos m with h0|h1
  · subst m
    filter_upwards [(len0_lim j).eventually_const_lt hj, eventually_ge_atTop j,
      eventually_gt_atTop 0] with N hN hjN hp
    have hh := (lt_div_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mp hN
    exact le_trans (by exact_mod_cast hh.le : M * scale N ≤ len 0 (N+j))
      ((len_strict 0 (by decide)).monotone (by omega))
  · have he : m = 1 := by omega
    subst m
    have hj' : (M:ℝ) < 2*10^j := by linarith [show (0:ℝ) ≤ M by positivity]
    filter_upwards [(len1even_lim j).eventually_const_lt hj', eventually_ge_atTop j,
      eventually_gt_atTop 0] with N hN hjN hp
    have hh := (lt_div_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mp hN
    exact le_trans (by exact_mod_cast hh.le : M * scale N ≤ len 1 (2*(N+j)))
      ((len_strict 1 (by decide)).monotone (by omega))

end Seam
#print axioms Seam.len0_lim_z
#print axioms Seam.len1even_lim_z
#print axioms Seam.len1odd_lim_z
#print axioms Seam.len_strict
#print axioms Seam.target_bound
#print axioms Seam.width_huge
