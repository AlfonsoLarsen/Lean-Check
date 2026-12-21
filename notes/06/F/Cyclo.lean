module

public import Mathlib

/-!
# Why a fixed number field matters

There are strictly increasing, positive cyclotomic integers below 1 whose
conjugates all have modulus at most 4 and whose Fredholm sum at 1/2 is 1/2.
The shrinking intervals used in the construction also imply convergence to 1.
-/

@[expose] public section
open Real Filter Topology
namespace Fred
noncomputable section

/-- The explicit cyclotomic condition on a real coefficient. -/
def Cyclo (c : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ ζ : ℂ, ζ ^ m = 1 ∧ (c:ℂ) = 2 + ζ + ζ⁻¹

/-- All conjugate roots of the minimal polynomial are bounded. -/
theorem Cyclo.bounded {c : ℝ} (h : Cyclo c) :
    IsIntegral ℤ (c:ℂ) ∧ ∀ y : ℂ, IsConjRoot ℚ (c:ℂ) y → ‖y‖ ≤ 4 := by
  obtain ⟨m,hm,ζ,hζ,hc⟩ := h
  rw [hc]
  have hz : IsIntegral ℤ ζ := IsIntegral.of_pow hm (by rw [hζ]; exact isIntegral_one)
  have hzinv : IsIntegral ℤ ζ⁻¹ := IsIntegral.of_pow hm
    (by rw [inv_pow, hζ, inv_one]; exact isIntegral_one)
  have htwo : IsIntegral ℤ (2:ℂ) := by
    simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 2)
  refine ⟨(htwo.add hz).add hzinv, ?_⟩
  intro y hy
  let L := algebraicClosure ℚ ℂ
  let z : L := ⟨ζ, mem_algebraicClosure_iff.mpr
    (IsIntegral.isAlgebraic (show IsIntegral ℚ ζ from hz.tower_top))⟩
  have hpow : z^m = 1 := by
    apply L.val.injective
    rw [map_pow, map_one]
    exact hζ
  have hroot : Polynomial.aeval y (minpoly ℚ (2 + z + z⁻¹)) = 0 := by
    rw [← minpoly.algHom_eq L.val L.val.injective,
        map_add, map_add, map_ofNat, map_inv₀]
    exact hy.aeval_eq_zero
  obtain ⟨φ,hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun s : L => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) hroot
  have hnorm : ‖φ z‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp
    rw [← norm_pow, ← map_pow, hpow, map_one, norm_one]
  rw [← hφ, map_add, map_add, map_ofNat, map_inv₀]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [Complex.norm_two, norm_inv, hnorm]
  norm_num

/-- Rational angles give the cyclotomic integers needed in the construction. -/
theorem cyclo_angle (q : ℚ) : Cyclo (2 + 2 * Real.cos ((q:ℝ) * π)) := by
  refine ⟨2 * q.den, Nat.mul_pos (by decide) q.den_pos,
    Complex.exp (q * π * Complex.I), Complex.exp_rat_mul_pi_mul_I_pow_two_mul_den q, ?_⟩
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_mul,
      Complex.ofReal_ratCast, Complex.cos.eq_1, neg_mul, Complex.exp_neg]
  push_cast
  ring

theorem cyclo_between {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 4) (hab : a < b) :
    ∃ c : ℝ, Cyclo c ∧ a < c ∧ c < b := by
  let t := ((a+b)/2 - 2)/2
  have ht₁ : -1 ≤ t := by dsimp [t]; linarith
  have ht₂ : t ≤ 1 := by dsimp [t]; linarith
  let f (r : ℝ) := 2 + 2 * Real.cos (r * π)
  have hf : Continuous f := by unfold f; fun_prop
  have hx : f (Real.arccos t / π) ∈ Set.Ioo a b := by
    unfold f
    rw [div_mul_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos ht₁ ht₂]
    unfold t
    exact ⟨by linarith,by linarith⟩
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open
    (isOpen_Ioo.preimage hf) ⟨_,hx⟩
  exact ⟨_,cyclo_angle q,hq⟩

/-- A step chosen from a much smaller interval than strict positivity requires. -/
private theorem cyclo_step {x R : ℝ} (hx : 0 < x) (hu : x ≤ 1/2)
    (hlo : x ≤ R) (hhi : R ≤ x+x^2/4) :
    ∃ c : ℝ, Cyclo c ∧ 1 - 5/4*x < c ∧ c < 1 - 3/4*x ∧
      x^2 ≤ R-c*x ∧ R-c*x ≤ x^2+(x^2)^2/4 := by
  have h2 : 0 < x^2 := sq_pos_of_pos hx
  have h4 : 0 < (x^2)^2 := sq_pos_of_pos h2
  have hx' : x^2 ≤ x/2 := by nlinarith
  have h24 : (x^2)^2 < x^2 := by nlinarith
  let a := (R-(x^2+(x^2)^2/4))/x
  let b := (R-x^2)/x
  have ha : 0 ≤ a := div_nonneg (by linarith) hx.le
  have hb : b ≤ 4 := (div_le_iff₀ hx).mpr (by linarith)
  have hab : a < b := (div_lt_div_iff_of_pos_right hx).mpr (by linarith)
  obtain ⟨c,hc,hl,hr⟩ := cyclo_between ha hb hab
  have hl' := (div_lt_iff₀ hx).mp hl
  have hr' := (lt_div_iff₀ hx).mp hr
  refine ⟨c,hc,?_,?_,by linarith,by linarith⟩
  · exact lt_of_mul_lt_mul_right (by linarith : (1 - 5/4*x)*x < c*x) hx.le
  · exact lt_of_mul_lt_mul_right (by linarith : c*x < (1 - 3/4*x)*x) hx.le

/-- Counterexample to replacing a fixed field by arbitrary algebraic integers
of bounded house. The terms are strictly increasing and converge to one. -/
theorem cyclo_counterexample :
    ∃ c : ℕ → ℝ, StrictMono c ∧ Tendsto c atTop (𝓝 1) ∧
      (∀ n, 0 < c n ∧ c n < 1 ∧ Cyclo (c n) ∧ IsIntegral ℤ (c n:ℂ) ∧
        ∀ y : ℂ, IsConjRoot ℚ (c n:ℂ) y → ‖y‖ ≤ 4) ∧
      HasSum (fun n => c n * (1/2:ℝ)^(2^n)) (1/2) := by
  let x (n : ℕ) := (1/2:ℝ)^(2^n)
  have hx (n : ℕ) : 0 < x n := by unfold x; positivity
  have hx0 : x 0 = 1/2 := by norm_num [x]
  have hxx (n : ℕ) : x (n+1) = (x n)^2 := by
    unfold x
    rw [pow_succ (2:ℕ), pow_mul]
  have hxu (n : ℕ) : x n ≤ 1/2 := by
    rw [← hx0]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.one_le_pow _ _ (by decide))
  have hxl : Tendsto x atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).comp
      (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).tendsto_atTop
  let State (n : ℕ) := {r : ℝ // x n ≤ r ∧ r ≤ x n + (x n)^2/4}
  choose a hcy hl hr hs hs' using fun (n : ℕ) (R : State n) =>
    cyclo_step (hx n) (hxu n) R.property.1 R.property.2
  let step (n : ℕ) (R : State n) : State (n+1) :=
    ⟨R.val - a n R * x n, by rw [hxx]; exact ⟨hs n R,hs' n R⟩⟩
  let r : (n : ℕ) → State n := Nat.rec (motive := State)
    ⟨x 0, le_rfl, le_add_of_nonneg_right (by positivity)⟩ step
  let c (n : ℕ) := a n (r n)
  have hL (n : ℕ) : 1 - 5/4*x n < c n := hl n _
  have hU (n : ℕ) : c n < 1 - 3/4*x n := hr n _
  have hc (n : ℕ) : 0 < c n := by linarith [hL n, hxu n]
  have h1 (n : ℕ) : c n < 1 := by linarith [hU n,hx n]
  refine ⟨c,?_,?_,fun n => ⟨hc n,h1 n,hcy n _,(hcy n (r n)).bounded⟩,?_⟩
  · refine strictMono_nat_of_lt_succ fun n => ?_
    have hn := hL (n+1)
    rw [hxx] at hn
    nlinarith [hU n,hx n,hxu n]
  · have hab := (tendsto_const_nhds (x := (1:ℝ))).sub (hxl.const_mul (5/4))
    rw [mul_zero,sub_zero] at hab
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hab tendsto_const_nhds
      (fun n => (hL n).le) (fun n => (h1 n).le)
  · have H (n : ℕ) :
        (∑ k ∈ Finset.range n, c k * x k) = (1/2:ℝ) - (r n).val := by
      induction n with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty, eq_comm, sub_eq_zero]
        exact hx0.symm
      | succ n ih =>
        have hstep : (r (n+1)).val = (r n).val - c n * x n := rfl
        rw [Finset.sum_range_succ,ih,hstep]
        ring
    have hr0 : Tendsto (fun n => (r n).val) atTop (𝓝 0) := by
      have hx' := hxl.add ((hxl.pow 2).div_const 4)
      norm_num at hx'
      exact squeeze_zero (fun n => (hx n).le.trans (r n).property.1)
        (fun n => (r n).property.2) hx'
    have hsum := (tendsto_const_nhds (x := (1/2:ℝ))).sub hr0
    rw [sub_zero] at hsum
    exact (hasSum_iff_tendsto_nat_of_nonneg (f := fun n => c n * x n)
      (fun n => mul_nonneg (hc n).le (hx n).le) _).mpr
      (hsum.congr fun n => (H n).symm)

end
end Fred
