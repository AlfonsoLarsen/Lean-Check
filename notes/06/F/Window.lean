module

public import F.Tails
public import AI.ManyOrbit

/-! Exact coefficients for the synchronized Fredholm windows.
The main power and its bounded shifts have one common scale.
The differences between their integer exponents and the scale
are absorbed by the field of coefficients of sublinear height. -/

@[expose] public section

open Filter Topology Height Seam SeamAI Star
namespace Fred
noncomputable section

variable {E : Subfield ℂ} {α : E} {d : ℕ} {c : ℕ → E}
    {u n : ℕ → ℕ} {U : Ultrafilter ℕ}

def Z (U : Ultrafilter ℕ) (α : E) (d : ℕ) (c : ℕ → E) (n : ℕ → ℕ) : H U E :=
  Seam.mk U (fun k => pref α d c (n k))

theorem Z_step (U : Ultrafilter ℕ) (α : E) (d : ℕ) (c : ℕ → E) (n : ℕ → ℕ) :
    Z U α d c (fun k => n k + 1) - Z U α d c n =
      Seam.mk U (fun k => α ^ (d ^ n k)) * Seam.mk U (fun k => c (n k)) := by
  unfold Z
  rw [← map_sub, ← map_mul]
  apply congrArg (Seam.mk U)
  funext k
  rw [Pi.sub_apply, Pi.mul_apply, pref_step, add_sub_cancel_left, mul_comm]

variable [NumberField E]

/-- A coefficient chosen at any index at which the normalized
exponents converge belongs to the moving coefficient field. -/
theorem window_coefficient (g : Frame U u) (hd : 2 ≤ d)
    (hc : Tendsto (fun j => logHeight₁ (c j) / (d:ℝ)^j) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop)
    {r : ℝ} (hs : Tendsto (fun k => (d:ℝ)^(n k) / (u k:ℝ)) atTop (𝓝 r)) :
    Seam.mk U (fun k => c (n k)) ∈ subK g E := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := (hc.comp hn).mul hs
  rw [zero_mul] at h
  apply (mem_R g).mpr
  intro ε hε
  filter_upwards [(h.eventually (gt_mem_nhds hε)).filter_mono g.up] with k hk
  change logHeight₁ (c (n k)) / (d:ℝ)^(n k) * ((d:ℝ)^(n k) / (u k:ℝ)) < ε at hk
  rw [div_mul_div_cancel₀ (pow_pos hd' _).ne'] at hk
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr (g.pos k))).mp hk).le

/-- A fixed backward shift of the synchronized exponents divides
their limiting weight by the appropriate power of the step. -/
theorem ratio_back (hd : 2 ≤ d) (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun k => (d:ℝ)^(n k) / (u k:ℝ)) atTop (𝓝 1)) (t : ℕ) :
    Tendsto (fun k => (d:ℝ)^(n k - t) / (u k:ℝ)) atTop (𝓝 (1 / (d:ℝ)^t)) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  refine (hs.div_const ((d:ℝ)^t)).congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop t)] with k hk
  rw [div_right_comm, pow_sub₀ _ hd'.ne' hk, ← div_eq_mul_inv]

theorem ratio_fwd
    (hs : Tendsto (fun k => (d:ℝ)^(n k) / (u k:ℝ)) atTop (𝓝 1)) (t : ℕ) :
    Tendsto (fun k => (d:ℝ)^(n k + t) / (u k:ℝ)) atTop (𝓝 ((d:ℝ)^t)) := by
  simpa only [pow_add, div_mul_eq_mul_div, one_mul] using hs.mul_const ((d:ℝ)^t)

/-- Exact decomposition of the summand at a backward shift.
The denominator m is any common multiple of the relevant powers. -/
theorem Z_back_step (g : Frame U u) (ha : α ≠ 0) (hd : 2 ≤ d)
    (hc : Tendsto (fun j => logHeight₁ (c j) / (d:ℝ)^j) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun k => (d:ℝ)^(n k) / (u k:ℝ)) atTop (𝓝 1))
    (t m : ℕ) (hm : 0 < m) (ht : d^t ∣ m) :
    ∃ a ∈ subK g E, Z U α d c (fun k => n k - t + 1) - Z U α d c (fun k => n k - t) =
      (scale U α u m) ^ (m / d^t) * a := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hr := ratio_back hd hn hs t
  have hca := window_coefficient g hd hc ((tendsto_sub_atTop_nat t).comp hn) hr
  have he : 1 / (d:ℝ)^t = ((m/d^t:ℕ):ℝ) / m := by
    apply (div_eq_div_iff (pow_pos hd' t).ne' hm'.ne').mpr
    rw [one_mul]
    exact_mod_cast (Nat.div_mul_cancel ht).symm
  rw [he] at hr
  have hr' : Tendsto (fun k => ((d^(n k-t) : ℕ):ℝ) / u k) atTop (𝓝 (((m/d^t:ℕ):ℝ)/m)) :=
    by simpa only [Nat.cast_pow] using hr
  obtain ⟨a,ha',_,he'⟩ := profile_factor g ha hm (v := fun k => d^(n k-t)) hr'
  refine ⟨_, (subK g E).mul_mem ha' hca, ?_⟩
  rw [Z_step U α d c (fun k => n k - t), he', mul_assoc]
  rfl

/-- Exact nonzero initial coefficient at every fixed forward shift. -/
theorem Z_fwd_step (g : Frame U u) (ha : α ≠ 0) (hd : 2 ≤ d)
    (hc : Tendsto (fun j => logHeight₁ (c j) / (d:ℝ)^j) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun k => (d:ℝ)^(n k) / (u k:ℝ)) atTop (𝓝 1))
    (hc0 : ∀ j, c j ≠ 0) (t : ℕ) :
    ∃ a ∈ subK g E, a ≠ 0 ∧
      Z U α d c (fun k => n k + t + 1) - Z U α d c (fun k => n k + t) =
        (scale U α u 1) ^ (d^t) * a := by
  have hr := ratio_fwd hs t
  have hca := window_coefficient g hd hc ((tendsto_add_atTop_nat t).comp hn) hr
  have hr' : Tendsto (fun k => ((d^(n k+t) : ℕ):ℝ) / u k) atTop
      (𝓝 (((d^t:ℕ):ℝ)/(↑(1:ℕ):ℝ))) := by
    simpa only [Nat.cast_pow, Nat.cast_one, div_one] using hr
  obtain ⟨a,ha',ha0,he'⟩ := profile_factor g ha (by decide : 0 < 1)
    (v := fun k => d^(n k+t)) hr'
  have hc' : Seam.mk U (fun k => c (n k + t)) ≠ 0 := by
    intro hh
    rw [← map_zero (Seam.mk U)] at hh
    obtain ⟨k,hk⟩ := (mk_eq.mp hh).exists
    exact hc0 _ hk
  refine ⟨_, (subK g E).mul_mem ha' hca, mul_ne_zero ha0 hc', ?_⟩
  rw [Z_step U α d c (fun k => n k + t), he', mul_assoc]
  rfl

/-- The leading constant in this height budget is independent of t. -/
theorem window_budget (α : E) (hd : 2 ≤ d)
    (hc : Tendsto (fun j => logHeight₁ (c j) / (d:ℝ)^j) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun k => (d:ℝ)^(n k) / (u k:ℝ)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, ∀ᶠ k in atTop,
      logHeight₁ (pref α d c (n k - t)) ≤ C * (u k:ℝ) / (d:ℝ)^t := by
  obtain ⟨C,hC,hb⟩ := pref_budget (α := α) hd hc
  refine ⟨C * 2, by positivity, fun t => ?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop t),
    hs.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    hs.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with k ht hk hk'
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : 0 < (u k:ℝ) := by
    by_contra! hu'
    have hu0 := le_antisymm hu' (Nat.cast_nonneg _)
    simp [hu0] at hk'
  have hl := ((div_lt_iff₀ hu).mp hk).le
  refine (hb (n k - t)).trans ((le_div_iff₀ (pow_pos hd' t)).mpr ?_)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ht, mul_assoc]
  exact mul_le_mul_of_nonneg_left hl hC.le

theorem Z_mem (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (hd : 2 ≤ d)
    (hc : Tendsto (fun j => logHeight₁ (c j) / (d:ℝ)^j) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop) : Z U α d c n ∈ S g E := by
  have hl := (pref_limit ha ha1 hd hc).comp hn
  exact (mem_S g).mpr (slow_const g _
    ((hl.norm.eventually (ge_mem_nhds (lt_add_one _))).filter_mono g.up))

theorem Z_back_mem (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (hd : 2 ≤ d)
    (hc : Tendsto (fun j => logHeight₁ (c j) / (d:ℝ)^j) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop) (t : ℕ) :
    Z U α d c (fun k => n k - t) ∈ S g E :=
  Z_mem g ha ha1 hd hc ((tendsto_sub_atTop_nat t).comp hn)

end
end Fred
