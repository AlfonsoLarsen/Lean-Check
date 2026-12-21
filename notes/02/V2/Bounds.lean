module

public import V2.Base

/-! Uniform estimates for evaluation of the first variable and extraction of an actual index. -/

@[expose] public section

open Filter Kepler.Fib
namespace Kepler.Moving
noncomputable section

theorem mk_le_iff {f g : ℕ → ℝ} : mk f ≤ mk g ↔ ∀ᶠ k in F, f k ≤ g k :=
  Germ.coe_le

theorem mk_lt_iff {f g : ℕ → ℝ} : mk f < mk g ↔ ∀ᶠ k in F, f k < g k :=
  Germ.coe_lt

theorem mk_abs_eq (f : ℕ → ℝ) : |mk f| = mk (fun k => |f k|) := by
  rw [Germ.abs_def]
  rfl

theorem choose_length {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (D : ℕ) :
    ∃ L : ℕ, b * (D ^ 2 * (4 * b ^ L)) < a ^ (L + 1) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hr : 1 < (a : ℝ) / b := (one_lt_div hb').mpr (by exact_mod_cast hab)
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt ((D:ℝ) ^ 2 * 4) hr
  replace hL := hL.trans_le (pow_le_pow_right₀ hr.le (Nat.le_succ L))
  rw [div_pow, lt_div_iff₀ (pow_pos hb' _)] at hL
  refine ⟨L, ?_⟩
  rw [show b * (D ^ 2 * (4 * b ^ L)) = D ^ 2 * 4 * b ^ (L + 1) by rw [pow_succ]; ring]
  exact_mod_cast hL

theorem residue_gap {a b : ℕ} (hb : 2 ≤ b) (hcop : a.Coprime b) (L : ℕ) :
    ¬ b ∣ a ^ (L + 1) := by
  intro hd
  have := (hcop.pow_left (L + 1)).symm.eq_one_of_dvd hd
  omega

theorem width_le {b L D n : ℕ} (i : Fin (D * (4 * b ^ L))) :
    (n / b ^ (L + 1)) * b * i.val ≤ 4 * (D * n) := by
  calc
    _ ≤ (n / b ^ (L + 1)) * b * (D * (4 * b ^ L)) := Nat.mul_le_mul_left _ i.isLt.le
    _ = 4 * (D * ((n / b ^ (L + 1)) * b ^ (L + 1))) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

theorem precision_le {b L D n : ℕ} (hb : 0 < b) (hd : 0 < D) (hn : b ^ (L + 1) ≤ n) :
    D ^ 2 * n + (n / b ^ (L + 1)) ≤ n / b ^ (L + 1) * (b * (D ^ 2 * (4 * b ^ L))) := by
  let d := b ^ (L + 1)
  have hd' : 0 < d := pow_pos hb _
  have hm : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd').mpr (by simpa [d] using hn)
  have hmul : d ≤ n / d * d := Nat.le_mul_of_pos_left _ hm
  have ha : n ≤ 2 * (n / d * d) := by
    have := Nat.lt_div_mul_add (a := n) hd'
    omega
  have hv : n / d ≤ D ^ 2 * (n / d * d) :=
    (Nat.le_mul_of_pos_right _ hd').trans (Nat.le_mul_of_pos_left _ (pow_pos hd _))
  calc
    _ ≤ D ^ 2 * (2 * (n / d * d)) + D ^ 2 * (n / d * d) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ha) hv
    _ = 3 * (D ^ 2 * (n / d * d)) := by ring
    _ ≤ 4 * (D ^ 2 * (n / d * d)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by unfold d; rw [pow_succ]; ring

theorem germ_scale_pos (u : ℕ → ℕ) (d : ℕ) : 0 < mk (fun k => t ^ (u k / d)) :=
  (mk_lt_iff (f := fun _ => 0) (g := fun k => t ^ (u k / d))).mpr
    (Eventually.of_forall fun _ => pow_pos t_pos _)

theorem small_real {u : ℕ → ℕ} (hu : StrictMono u) {b D L : ℕ}
    (hb : 0 < b) (hD : 0 < D) {z : ℕ → ℝ} {v : H}
    (htiny : |mk (fun k => t ^ (u k / b ^ (L + 1))) * v| < 1)
    (hne : mk z ≠ 0)
    (he : mk z = mk (fun k => t ^ (u k / b ^ (L + 1))) ^ (b * (D ^ 2 * (4 * b ^ L))) * v) :
    ∀ᶠ k in F, 0 < |z k| ∧ |z k| ≤ t ^ (D ^ 2 * u k) := by
  let U := mk (fun k => t ^ (u k / b ^ (L + 1)))
  let T := mk (fun k => t ^ (D ^ 2 * u k))
  have hU : 0 < U := germ_scale_pos _ _
  have hpow : U ^ (b * (D ^ 2 * (4 * b ^ L))) ≤ T * U := by
    apply (mk_le_iff (f := fun k => (t ^ (u k / b ^ (L + 1))) ^ (b * (D ^ 2 * (4 * b ^ L))))
      (g := fun k => t ^ (D ^ 2 * u k) * t ^ (u k / b ^ (L + 1)))).mpr
    filter_upwards [((hu.tendsto_atTop.eventually (eventually_ge_atTop (b ^ (L + 1)))).filter_mono
      Nat.hyperfilter_le_atTop)] with k hk
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one t_pos.le t_lt_one.le (precision_le hb hD hk)
  have hT : 0 ≤ T := ((mk_lt_iff (f := fun _ => 0) (g := fun k => t ^ (D ^ 2 * u k))).mpr
    (Eventually.of_forall fun _ => pow_pos t_pos _)).le
  have hupper : |mk z| ≤ T := by
    rw [he, abs_mul, abs_of_pos (pow_pos hU _)]
    rw [abs_mul, abs_of_pos hU] at htiny
    exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg v)).trans
      (by rw [mul_assoc]; exact mul_le_of_le_one_right hT htiny.le)
  have hpos := abs_pos.mpr hne
  rw [mk_abs_eq] at hpos hupper
  exact ((mk_lt_iff (f := fun _ => 0)).mp hpos).and (mk_le_iff.mp hupper)

end
end Kepler.Moving
