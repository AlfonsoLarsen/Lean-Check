module

public import Seam.Data
public import Seam.Budget

/-! Shifts of size o(u k) have small height. The local absolute value of
the scale beats every sequence of subexponential size. -/
@[expose] public section
open Filter Topology Height

namespace Seam
noncomputable section
variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ} (g : Frame U u)
  {α : E} {a b J : ℕ}

lemma val_pow (α : E) (n : ℕ) : ((α ^ n : E) : ℂ) = (α:ℂ) ^ n := map_pow E.subtype _ _

lemma norm_pos_alpha (ha : α ≠ 0) : 0 < ‖(α : ℂ)‖ :=
  norm_pos_iff.mpr (fun h => ha (Subtype.ext h))

def scale (U : Ultrafilter ℕ) (α : E) (u : ℕ → ℕ) (d : ℕ) :=
  mk U (fun k => α ^ (u k / d))

lemma scale_ne (ha : α ≠ 0) (d : ℕ) : scale U α u d ≠ 0 := by
  intro hh
  change mk U _ = mk U (fun _ => (0:E)) at hh
  obtain ⟨k,hk⟩ := (mk_eq.mp hh).exists
  exact pow_ne_zero _ ha hk

lemma scale_S (ha1 : ‖(α:ℂ)‖ < 1) (d : ℕ) : scale U α u d ∈ S g E := by
  apply (mem_S _).mpr
  refine slow_const g 1 (Eventually.of_forall fun k => ?_)
  simp only [val_pow,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ha1.le

lemma scale_tiny (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) {d : ℕ} (hd : 0 < d)
    (x : H U E) (hx : x ∈ S g E) : scale U α u d * x ≠ -1 := by
  obtain ⟨f,rfl,hf⟩ := hx
  intro heq
  let t := ‖(α:ℂ)‖
  have ht : 0 < t := norm_pos_alpha ha
  have hn : Real.log t < 0 := Real.log_neg ht ha1
  let ε := -Real.log t / (2 * d)
  have he : 0 < ε := div_pos (neg_pos.mpr hn) (by positivity)
  have heq' : mk U (fun k => α ^ (u k / d) * f k) = mk U (fun _ => (-1:E)) := heq
  obtain ⟨k,hk,hd',hfk⟩ := ((mk_eq.mp heq').and
    (((g.mono.tendsto_atTop.eventually (eventually_ge_atTop d)).filter_mono g.up).and
      (hf ε he))).exists
  have hfloor : u k < 2 * d * (u k / d) := by
    have h1 : 1 ≤ u k / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hd')
    have h2 := Nat.mul_le_mul_left d h1
    have h3 := Nat.lt_mul_div_succ (u k) hd
    nlinarith only [h2,h3]
  have hcast : (u k : ℝ) < 2 * (d : ℝ) * (↑(u k / d) : ℝ) := by exact_mod_cast hfloor
  have hε : ε * (u k : ℝ) < -Real.log t * (↑(u k / d) : ℝ) := by
    rw [show ε = -Real.log t / (2 * d) by rfl, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    convert mul_lt_mul_of_pos_left hcast (neg_pos.mpr hn) using 1
    ring
  have hprod : t ^ (u k / d) * Real.exp (ε * u k) < 1 := by
    rw [← Real.exp_log ht, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith only [hε]
  have hnrm := congrArg (fun v : E => ‖(v:ℂ)‖) hk
  simp only [Subfield.coe_mul, Subfield.coe_neg, Subfield.coe_one, val_pow,
    norm_mul,norm_pow,norm_neg,norm_one] at hnrm
  exact (ne_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hfk
    (pow_nonneg ht.le _)) hprod)) hnrm

variable [NumberField E]
theorem R_le_S : R g E ≤ S g E := by
  rintro _ ⟨f,rfl,hf⟩
  apply (mem_S _).mpr
  intro ε he
  filter_upwards [hf ε he] with k hk
  exact (norm_le_exp_height _).trans (Real.exp_le_exp.mpr hk)

lemma shift_R (ha : α ≠ 0) {p q : ℕ → ℕ}
    (hd : Tendsto (fun k => ((p k:ℝ) - q k) / u k) atTop (𝓝 0)) :
    mk U (fun k => α ^ p k / α ^ q k) ∈ R g E := by
  apply (mem_R _).mpr
  intro ε he
  have hz := hd.abs.mul_const (logHeight₁ α)
  rw [abs_zero,zero_mul] at hz
  filter_upwards [(hz.eventually (gt_mem_nhds he)).filter_mono g.up] with k hk
  change |((p k:ℝ) - q k) / u k| * logHeight₁ α < ε at hk
  rw [abs_div,abs_of_pos (show (0:ℝ) < u k from Nat.cast_pos.mpr (g.pos k)),div_mul_eq_mul_div] at hk
  have hd' := ((div_lt_iff₀ (Nat.cast_pos.mpr (g.pos k))).mp hk).le
  rw [← zpow_natCast α (p k), ← zpow_natCast α (q k), ← zpow_sub₀ ha, logHeight₁_zpow,
    ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast]
  exact hd'

def factor (α : E) (u : ℕ → ℕ) (a b J j k : ℕ) :=
  α ^ (u (k+j)) / α ^ ((a^j * b^(J-j)) * (u k / b^J))

lemma factor_R (ha : α ≠ 0) (hb : 2 ≤ b)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (hJ : 0 < J) {j : ℕ} (hj : j ≤ J) :
    mk U (factor α u a b J j) ∈ R g E := by
  cases J with
  | zero => omega
  | succ l =>
    exact shift_R g ha (Kepler.Moving.offset_limit g.mono g.pos hb hl hj)

end
end Seam
