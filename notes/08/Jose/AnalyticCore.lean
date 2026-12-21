module
public import Mathlib

@[expose] public section

/-! # The analytic transfer for Josephus generating functions

Falling factorial moments allow direct access to every derivative.
The coefficient bound needed here is just 0 ≤ J(n) ≤ n.
-/

open Filter Topology Polynomial
noncomputable section
namespace Jose

/-- The order-s falling-factorial moment of the ordinary generating series. -/
def fallingMoment (a : ℕ → ℕ) (s : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (a n : ℝ) * (n.descFactorial s : ℝ) * z^n

private theorem sumFall {a : ℕ → ℕ} (ha : ∀ n, a n ≤ n)
    (s : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    HasSum (fun n : ℕ => (a n : ℝ) * (n.descFactorial s : ℝ) * z^n)
      (fallingMoment a s z) := by
  apply Summable.hasSum
  have hn : ‖z‖ < 1 := by rwa [Real.norm_of_nonneg hz.le]
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
      (summable_pow_mul_geometric_of_norm_lt_one (s+1) hn)
  intro n
  rw [pow_succ']
  gcongr
  · exact_mod_cast ha n
  · exact_mod_cast Nat.descFactorial_le_pow n s

private def fallTerm (a : ℕ → ℕ) (s n : ℕ) (z : ℝ) : ℝ :=
  (a n : ℝ) * (n.descFactorial s : ℝ) * z^(n-s)

private theorem fallTerm_eq {a : ℕ → ℕ} (s n : ℕ) {z : ℝ} (hz : 0 < z) :
    fallTerm a s n z = (a n : ℝ) * n.descFactorial s * z^n * (z^s)⁻¹ := by
  unfold fallTerm
  rcases le_or_gt s n with h|h
  · rw [pow_sub₀ _ (ne_of_gt hz)]
    · ring
    · exact h
  · simp [Nat.descFactorial_of_lt h]

private theorem sumFallTerm {a : ℕ → ℕ} (ha : ∀ n, a n ≤ n)
    (s : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    HasSum (fun n => fallTerm a s n z) (fallingMoment a s z * (z^s)⁻¹) :=
  ((sumFall ha s hz hz').mul_right _).congr_fun (fun n => fallTerm_eq s n hz)

private theorem fallTerm_step (a : ℕ → ℕ) (s n : ℕ) (z : ℝ) :
    HasDerivAt (fallTerm a s n) (fallTerm a (s+1) n z) z := by
  unfold fallTerm
  convert (hasDerivAt_pow (n-s) z).const_mul
    ((a n : ℝ) * (n.descFactorial s : ℝ)) using 1
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
  ring

private theorem derivFall {a : ℕ → ℕ} (ha : ∀ n, a n ≤ n)
    (s : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    HasDerivAt (fun x => ∑' n, fallTerm a s n x)
      (∑' n, fallTerm a (s+1) n z) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz'
  have h0r := hz.trans hzr
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fallTerm a s) (g' := fallTerm a (s+1))
    (sumFallTerm ha (s+1) h0r hr).summable
    isOpen_Ioo isPreconnected_Ioo (fun n x _ => fallTerm_step a s n x)
    ?_ (show z ∈ Set.Ioo 0 r from ⟨hz,hzr⟩)
    (sumFallTerm ha s hz hz').summable ⟨hz,hzr⟩
  intro n x hx
  obtain ⟨h0x,hxr⟩ := hx
  unfold fallTerm
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

/-- Termwise differentiation on the interior of the positive real unit interval. -/
theorem iteratedDeriv_fallingMoment {a : ℕ → ℕ} (ha : ∀ n, a n ≤ n)
    (s : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    iteratedDeriv s (fun x : ℝ => ∑' n, (a n : ℝ) * x^n) z =
      fallingMoment a s z * (z^s)⁻¹ := by
  induction s generalizing z with
  | zero => simp [fallingMoment]
  | succ s ih =>
    rw [iteratedDeriv_succ, ← (sumFallTerm ha (s+1) hz hz').tsum_eq]
    refine (HasDerivAt.congr_of_eventuallyEq (derivFall ha s hz hz') ?_).deriv
    filter_upwards [Ioo_mem_nhds hz hz'] with x hx
    exact (ih hx.1 hx.2).trans (sumFallTerm ha s hx.1 hx.2).tsum_eq.symm


private theorem succFalling (n s : ℕ) :
    (n+1).descFactorial s = n.descFactorial s + s * n.descFactorial (s-1) := by
  cases s with
  | zero => simp
  | succ s =>
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.succ_sub_one,
      ← Nat.add_mul]
    rcases le_or_gt s n with h|h
    · rw [show n-s + (s+1) = n+1 by omega]
    · simp [Nat.descFactorial_of_lt h]

private theorem shiftedFall {a : ℕ → ℕ} (ha : ∀ n, a n ≤ n)
    (s : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    HasSum (fun n : ℕ => (a (n-1) : ℝ) * (n.descFactorial s : ℝ) * z^n)
      ((fallingMoment a s z + s * fallingMoment a (s-1) z) * z) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.zero_sub,
    show a 0 = 0 from Nat.eq_zero_of_le_zero (ha 0)]
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  refine (((sumFall ha s hz hz').add
    ((sumFall ha (s-1) hz hz').mul_left (s : ℝ))).mul_right z).congr_fun ?_
  intro n
  rw [Nat.add_sub_cancel, succFalling, Nat.cast_add, Nat.cast_mul, pow_succ]
  ring

/-- Backward difference acts triangularly on falling-factorial moments. -/
theorem sum_backward {a : ℕ → ℕ} (ha : ∀ n, a n ≤ n)
    (s : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    HasSum (fun n : ℕ => ((a n : ℝ) - (a (n-1) : ℝ)) * (n.descFactorial s : ℝ) * z^n)
      ((1-z)*fallingMoment a s z - z*s*fallingMoment a (s-1) z) := by
  rw [show (1-z)*fallingMoment a s z - z*s*fallingMoment a (s-1) z =
      fallingMoment a s z - (fallingMoment a s z + s * fallingMoment a (s-1) z)*z by ring]
  refine ((sumFall ha s hz hz').sub (shiftedFall ha s hz hz')).congr_fun ?_
  intro n
  ring

end Jose
