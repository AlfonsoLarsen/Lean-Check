module
public import Jose.RichLimit

@[expose] public section

open Filter Topology

namespace Jose.Ratios

variable {l : Filter ℕ} {a : ℕ → ℕ} {r : ℝ}

/-- Every normalized value above its reference along one orbit is a power
of its limiting ratio. No regularity of the moving indices is needed. -/
lemma power_of_limit [l.NeBot] (hm : StrictMono a) (hr : 1 < r)
    (ht : Tendsto (fun k => (a (k+1):ℝ) / a k) atTop (𝓝 r))
    {m n : ℕ → ℕ} (hm' : Tendsto m l atTop) {c : ℝ} (hc : 1 < c)
    (hv : Tendsto (fun z => (a (n z) : ℝ) / a (m z)) l (𝓝 c)) :
    ∃ d : ℕ, 0 < d ∧ r ^ d = c := by
  by_contra H
  have h (d : ℕ) : r ^ d < c := by
    induction d with
    | zero => simpa only [pow_zero] using hc
    | succ d ih =>
      apply lt_of_le_of_ne _ (fun e => H ⟨d+1, Nat.succ_pos _, e⟩)
      apply le_of_tendsto_of_tendsto ((shiftRatio hm ht (d+1)).comp hm') hv
      filter_upwards [((shiftRatio hm ht d).comp hm').eventually_lt hv ih,
        (hm.tendsto_atTop.comp hm').eventually (eventually_gt_atTop 0)] with z hz hp
      change (a (m z + d) : ℝ) / a (m z) < (a (n z) : ℝ) / a (m z) at hz
      have hs : 0 < (a (m z) : ℝ) := Nat.cast_pos.mpr hp
      have hi : m z + d < n z :=
        hm.lt_iff_lt.mp (Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hs).mp hz))
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (hm.monotone (by simpa only [← Nat.add_assoc] using
          (Nat.succ_le_of_lt hi)))) hs.le
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt c hr
  exact (h d).not_ge hd.le

/-- Two moving positions in one orbit with ratio tending to one agree eventually. -/
lemma eq_of_limit_one (hm : StrictMono a) (hr : 1 < r)
    (ht : Tendsto (fun k => (a (k+1):ℝ) / a k) atTop (𝓝 r))
    {m n : ℕ → ℕ} (hm' : Tendsto m l atTop) (hn' : Tendsto n l atTop)
    (hv : Tendsto (fun z => (a (n z) : ℝ) / a (m z)) l (𝓝 1)) :
    ∀ᶠ z in l, m z = n z := by
  have same {m n : ℕ → ℕ} (h : Tendsto m l atTop)
      (hx : Tendsto (fun z => (a (n z) : ℝ) / a (m z)) l (𝓝 1)) :
      ∀ᶠ z in l, n z ≤ m z := by
    filter_upwards [hx.eventually_lt (ht.comp h) hr,
        (hm.tendsto_atTop.comp h).eventually (eventually_gt_atTop 0)] with z hz hp
    have hs : 0 < (a (m z) : ℝ) := Nat.cast_pos.mpr hp
    change (a (n z) : ℝ) / a (m z) < (a (m z + 1) : ℝ) / a (m z) at hz
    exact Nat.le_of_lt_succ (hm.lt_iff_lt.mp
      (Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hs).mp hz)))
  have hw : Tendsto (fun z => (a (m z) : ℝ) / a (n z)) l (𝓝 1) := by
    simpa only [inv_div, inv_one] using hv.inv₀ one_ne_zero
  filter_upwards [same hm' hv, same hn' hw] with z hz hz'
  exact le_antisymm hz' hz

/-- If the reference grows faster than the absolute error, relative error vanishes. -/
lemma ratio_near {x y N : ℕ → ℕ} (hl : l ≤ atTop) (hN : ∀ z, 0 < N z)
    (hx : ∀ z, (z+1)*N z ≤ x z)
    (hy : ∀ᶠ z in l, Nat.dist (x z) (y z) < N z) :
    Tendsto (fun z => (y z : ℝ) / x z) l (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₀ : Tendsto (fun z : ℕ => ((z:ℝ)+1)⁻¹) l (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun z : ℕ => show (z:ℝ) ≤ (z:ℝ)+1 by linarith)
        tendsto_natCast_atTop_atTop)).mono_left hl
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h₀
  filter_upwards [hy] with z hz
  have hn : 0 < (N z : ℝ) := Nat.cast_pos.mpr (hN z)
  have hxx : ((z:ℝ)+1)*N z ≤ x z := by exact_mod_cast hx z
  have hxp : 0 < (x z : ℝ) := lt_of_lt_of_le (by positivity) hxx
  rw [Real.norm_eq_abs, div_sub_one hxp.ne', abs_div, abs_of_pos hxp, ← one_div]
  apply (div_le_div_iff₀ hxp (by positivity : 0 < (z:ℝ)+1)).mpr
  rw [one_mul, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (z:ℝ)+1)) hxx
  rw [Nat.dist_eq_max_sub_min] at hz
  have h1 : y z ≤ N z + x z := by omega
  have h2 : x z ≤ N z + y z := by omega
  apply abs_sub_le_iff.mpr
  exact ⟨sub_le_iff_le_add.mpr (by exact_mod_cast h1),
    sub_le_iff_le_add.mpr (by exact_mod_cast h2)⟩

lemma near_index_atTop {x N n : ℕ → ℕ} (hl : l ≤ atTop) (hN : ∀ z, 0 < N z)
    (hm : StrictMono a) (hx : ∀ z, (z+1)*N z ≤ x z)
    (hy : ∀ᶠ z in l, Nat.dist (x z) (a (n z)) < N z) :
    Tendsto n l atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hy, (eventually_ge_atTop (a b)).filter_mono hl] with z hz he
  apply hm.le_iff_le.mp
  have hg := hx z
  rw [Nat.succ_mul] at hg
  have hux : z ≤ z * N z := Nat.le_mul_of_pos_right _ (hN z)
  rw [Nat.dist_eq_max_sub_min] at hz
  omega

end Jose.Ratios
