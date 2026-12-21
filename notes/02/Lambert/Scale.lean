module

public import Lambert.Basic

/-! Decaimiento en la escala de Lambert y extracción de un índice efectivo. -/

@[expose] public section

open Filter Topology Kepler.Moving
namespace Kepler.Lambert

theorem tiny {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u) (d : ℕ) (hd : 0 < d) :
    ∀ x : H, x ∈ S u hu → |(mk fun k => (t B) ^ (u k / d)) * x| < 1 := by
  intro x hx
  have hl := Real.log_neg (t_pos hB) (t_lt_one hB)
  have hd' : 0 < (2 : ℝ) * d := by positivity
  let ε := -Real.log (t B) / (2 * d)
  have he : 0 < ε := div_pos (neg_pos.mpr hl) hd'
  have ht : 0 ≤ (mk fun k => (t B) ^ (u k / d)) :=
    Germ.coe_le.mpr (Eventually.of_forall fun _ => pow_nonneg (t_pos hB).le _)
  rw [abs_mul, abs_of_nonneg ht]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((mem_iff.mp hx) _ he) ht) ?_
  change mk (fun k => (t B) ^ (u k / d) * Real.exp (ε * (u k : ℝ))) < mk (fun _ => 1)
  apply Germ.coe_lt.mpr
  apply eventually_hyper
  filter_upwards [tendsto_atTop.mp hu.tendsto_atTop d] with k hk
  change (t B) ^ (u k / d) * Real.exp (ε * (u k : ℝ)) < 1
  have hfloor : u k < 2 * d * (u k / d) := by
    have h1 : 1 ≤ u k / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hk)
    have h2 := Nat.mul_le_mul_left d h1
    have h3 := Nat.lt_mul_div_succ (u k) hd
    nlinarith only [h2,h3]
  have hcast : (u k : ℝ) < 2 * (d : ℝ) * (↑(u k / d) : ℝ) := by exact_mod_cast hfloor
  have hε : ε * (u k : ℝ) < -Real.log (t B) * (↑(u k / d) : ℝ) := by
    rw [show ε = -Real.log (t B) / (2 * d) by rfl, div_mul_eq_mul_div, div_lt_iff₀ hd']
    convert mul_lt_mul_of_pos_left hcast (neg_pos.mpr hl) using 1
    ring
  rw [← Real.exp_log (t_pos hB), ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith only [hε]

theorem germ_scale_pos {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (d : ℕ) :
    0 < mk (fun k => (t B) ^ (u k / d)) :=
  (mk_lt_iff (f := fun _ => 0) (g := fun k => (t B) ^ (u k / d))).mpr
    (Eventually.of_forall fun _ => pow_pos (t_pos hB) _)

theorem small_real {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : StrictMono u) {b D L : ℕ}
    (hb : 0 < b) (hD : 0 < D) {z : ℕ → ℝ} {v : H}
    (htiny : |mk (fun k => (t B) ^ (u k / b ^ (L + 1))) * v| < 1)
    (hne : mk z ≠ 0)
    (he : mk z = mk (fun k => (t B) ^ (u k / b ^ (L + 1))) ^ (b * (D ^ 2 * (4 * b ^ L))) * v) :
    ∀ᶠ k in F, 0 < |z k| ∧ |z k| ≤ (t B) ^ (D ^ 2 * u k) := by
  let U := mk (fun k => (t B) ^ (u k / b ^ (L + 1)))
  let T := mk (fun k => (t B) ^ (D ^ 2 * u k))
  have hU : 0 < U := germ_scale_pos hB _ _
  have hpow : U ^ (b * (D ^ 2 * (4 * b ^ L))) ≤ T * U := by
    apply (mk_le_iff (f := fun k => ((t B) ^ (u k / b ^ (L + 1))) ^ (b * (D ^ 2 * (4 * b ^ L))))
      (g := fun k => (t B) ^ (D ^ 2 * u k) * (t B) ^ (u k / b ^ (L + 1)))).mpr
    filter_upwards [((hu.tendsto_atTop.eventually (eventually_ge_atTop (b ^ (L + 1)))).filter_mono
      Nat.hyperfilter_le_atTop)] with k hk
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one (t_pos hB).le (t_lt_one hB).le (precision_le hb hD hk)
  have hT : 0 ≤ T := ((mk_lt_iff (f := fun _ => 0) (g := fun k => (t B) ^ (D ^ 2 * u k))).mpr
    (Eventually.of_forall fun _ => pow_pos (t_pos hB) _)).le
  have hupper : |mk z| ≤ T := by
    rw [he, abs_mul, abs_of_pos (pow_pos hU _)]
    rw [abs_mul, abs_of_pos hU] at htiny
    exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg v)).trans
      (by rw [mul_assoc]; exact mul_le_of_le_one_right hT htiny.le)
  have hpos := abs_pos.mpr hne
  rw [mk_abs_eq] at hpos hupper
  exact ((mk_lt_iff (f := fun _ => 0)).mp hpos).and (mk_le_iff.mp hupper)

theorem scale_mem {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u) (d : ℕ) :
    (mk fun k => (t B) ^ (u k / d)) ∈ S u hu := by
  apply mem_iff.mpr
  refine slow_of_abs_le_const u hu (c := 1) ?_
  rw [abs_of_pos (germ_scale_pos hB u d)]
  exact mk_le_iff.mpr (Eventually.of_forall fun k =>
    pow_le_one₀ (t_pos hB).le (t_lt_one hB).le)

end Kepler.Lambert
