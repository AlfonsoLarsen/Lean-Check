module

public import V2.Base

/-! Subexponential germs and a strict comparison with the Binet scale. -/

@[expose] public section

open Filter Kepler.Fib
namespace Kepler.Moving

theorem eventually_hyper {p : ℕ → Prop} (hp : ∀ᶠ k in atTop, p k) :
    ∀ᶠ k in F, p k :=
  hp.filter_mono (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem const_le_exp (u : ℕ → ℕ) (hu : StrictMono u) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in F, c ≤ Real.exp (ε * (u k : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
  apply eventually_hyper
  filter_upwards [tendsto_atTop.mp hu.tendsto_atTop N] with k hk
  have h : c / ε ≤ (u k : ℝ) := hN.le.trans (Nat.cast_le.mpr hk)
  have hc : c ≤ ε * (u k : ℝ) := (div_le_iff₀' hε).mp h
  exact (hc.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)

theorem slow_const (u : ℕ → ℕ) (hu : StrictMono u) (c : ℝ) :
    Slow u (mk fun _ => c) := by
  intro ε hε
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    exact Germ.coe_le.mpr (const_le_exp u hu (-c) hε)
  · exact Germ.coe_le.mpr (const_le_exp u hu c hε)

theorem slow_of_abs_le_const (u : ℕ → ℕ) (hu : StrictMono u) {x : H} {c : ℝ}
    (h : |x| ≤ mk (fun _ => c)) : Slow u x := by
  intro ε hε
  exact h.trans (Germ.coe_le.mpr (const_le_exp u hu c hε))

theorem slow_neg {u : ℕ → ℕ} {x : H} (hx : Slow u x) : Slow u (-x) := by
  intro ε hε
  rw [abs_neg]
  exact hx ε hε

theorem slow_add {u : ℕ → ℕ} (hu : StrictMono u) {x y : H} (hx : Slow u x) (hy : Slow u y) :
    Slow u (x + y) := by
  intro ε hε
  have hp := half_pos hε
  refine (abs_add_le x y).trans ((add_le_add (hx _ hp) (hy _ hp)).trans ?_)
  change mk (fun k => Real.exp (ε / 2 * (u k : ℝ)) + Real.exp (ε / 2 * (u k : ℝ))) ≤ eg u ε
  apply Germ.coe_le.mpr
  filter_upwards [const_le_exp u hu 2 hp] with k hk
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

theorem slow_mul {u : ℕ → ℕ} {x y : H} (hx : Slow u x) (hy : Slow u y) :
    Slow u (x * y) := by
  intro ε hε
  have hp := half_pos hε
  rw [abs_mul]
  refine (mul_le_mul (hx _ hp) (hy _ hp) (abs_nonneg _)
    ((abs_nonneg _).trans (hx _ hp))).trans_eq ?_
  change mk (fun k => Real.exp (ε / 2 * (u k : ℝ)) * Real.exp (ε / 2 * (u k : ℝ))) = eg u ε
  apply congrArg mk
  funext k
  rw [← Real.exp_add]
  congr 1
  ring

/-- Germs bounded by every positive exponential in the increasing sequence u. -/
noncomputable def S (u : ℕ → ℕ) (hu : StrictMono u) : Subring H where
  carrier := {x | Slow u x}
  one_mem' := slow_const u hu 1
  zero_mem' := slow_const u hu 0
  add_mem' := slow_add hu
  mul_mem' := slow_mul
  neg_mem' := slow_neg

theorem mem_iff {u : ℕ → ℕ} {hu : StrictMono u} {x : H} : x ∈ S u hu ↔ Slow u x := Iff.rfl

/-- Every fixed denominator preserves exponential decay, even after a slow multiplier. -/
theorem tiny (u : ℕ → ℕ) (hu : StrictMono u) (d : ℕ) (hd : 0 < d) :
    ∀ x : H, x ∈ S u hu → |(mk fun k => t ^ (u k / d)) * x| < 1 := by
  intro x hx
  have hl := Real.log_neg t_pos t_lt_one
  have hd' : 0 < (2 : ℝ) * d := by positivity
  let ε := -Real.log t / (2 * d)
  have he : 0 < ε := div_pos (neg_pos.mpr hl) hd'
  have ht : 0 ≤ (mk fun k => t ^ (u k / d)) :=
    Germ.coe_le.mpr (Eventually.of_forall fun _ => pow_nonneg t_pos.le _)
  rw [abs_mul, abs_of_nonneg ht]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((mem_iff.mp hx) _ he) ht) ?_
  change mk (fun k => t ^ (u k / d) * Real.exp (ε * (u k : ℝ))) < mk (fun _ => 1)
  apply Germ.coe_lt.mpr
  apply eventually_hyper
  filter_upwards [tendsto_atTop.mp hu.tendsto_atTop d] with k hk
  change t ^ (u k / d) * Real.exp (ε * (u k : ℝ)) < 1
  have hfloor : u k < 2 * d * (u k / d) := by
    have h1 : 1 ≤ u k / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hk)
    have h2 := Nat.mul_le_mul_left d h1
    have h3 := Nat.lt_mul_div_succ (u k) hd
    nlinarith only [h2,h3]
  have hcast : (u k : ℝ) < 2 * (d : ℝ) * (↑(u k / d) : ℝ) := by exact_mod_cast hfloor
  have hε : ε * (u k : ℝ) < -Real.log t * (↑(u k / d) : ℝ) := by
    rw [show ε = -Real.log t / (2 * d) by rfl, div_mul_eq_mul_div, div_lt_iff₀ hd']
    convert mul_lt_mul_of_pos_left hcast (neg_pos.mpr hl) using 1
    ring
  rw [← Real.exp_log t_pos, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith only [hε]

end Kepler.Moving
