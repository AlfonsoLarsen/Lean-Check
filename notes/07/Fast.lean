module
public import Core

@[expose] public section


/-!
# Substitution in a fixed polynomial

At every prescribed scale a single extra power of 10^(scale N)
absorbs any fixed multiplier. This gives stability under finite
addition and under multiplication by an eventually bounded sequence.
-/

open Filter Finset
noncomputable section
namespace Seam

private lemma absorb_factor {u : ℕ → ℝ} (h : Small u)
    (C : ℝ) (M : ℕ) :
    ∀ᶠ N in atTop, C * |u N| ≤ 1 / (10 : ℝ)^(M * scale N) := by
  obtain ⟨K, hK⟩ := exists_nat_ge C
  filter_upwards [h (M + 1), eventually_ge_atTop K] with N hN hNK
  have hk : K ≤ 10 ^ (scale N) :=
    (hNK.trans (Nat.le_mul_of_pos_right N (by positivity : 0 < (10 : ℕ)^N))).trans
      (Nat.lt_pow_self (a := 10) (by decide)).le
  have hc : C ≤ (10 : ℝ)^scale N := hK.trans (by exact_mod_cast hk)
  calc
    _ ≤ (10 : ℝ)^scale N * |u N| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ (10 : ℝ)^scale N * (1 / 10^((M+1) * scale N)) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by
      rw [add_mul, one_mul, pow_add]
      field_simp

private lemma add_small {u v : ℕ → ℝ} (hu : Small u) (hv : Small v) :
    Small (fun N => u N + v N) := by
  intro M
  filter_upwards [absorb_factor hu 2 M, absorb_factor hv 2 M] with N hN hN'
  exact (abs_add_le _ _).trans (by linarith)

private lemma mul_small {u v : ℕ → ℝ} {C : ℝ} (hu : Small u)
    (hv : ∀ᶠ N in atTop, |v N| ≤ C) : Small (fun N => u N * v N) := by
  intro M
  filter_upwards [absorb_factor hu C M, hv] with N hN hN'
  rw [abs_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_right hN' (abs_nonneg _)).trans hN

private lemma mul_diff_small {x y : ℝ} {X Y : ℕ → ℝ}
    (hx : Small (fun N => x - X N)) (hy : Small (fun N => y - Y N)) :
    Small (fun N => x*y - X N * Y N) := by
  have hX : ∀ᶠ N in atTop, |X N| ≤ |x| + 1 := by
    filter_upwards [hx 0] with N hn
    simp only [zero_mul, pow_zero, div_one] at hn
    have ht := abs_add_le (X N - x) x
    rw [sub_add_cancel, abs_sub_comm] at ht
    linarith
  have hy' : ∀ᶠ _N : ℕ in atTop, |y| ≤ |y| := Eventually.of_forall fun _ => le_rfl
  have hs := add_small (mul_small hx (v := fun _ => y) hy') (mul_small hy hX)
  convert hs using 1
  funext N
  ring

private lemma const_diff_small (x : ℝ) : Small (fun _ => x - x) := by
  intro M
  exact Eventually.of_forall fun N => by rw [sub_self, abs_zero]; positivity

private lemma pow_diff_small {x : ℝ} {X : ℕ → ℝ}
    (hx : Small (fun N => x - X N)) (k : ℕ) :
    Small (fun N => x^k - (X N)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const_diff_small 1
  | succ k ih =>
    simp only [pow_succ]
    exact mul_diff_small (X := fun N => X N ^ k) ih hx

private lemma sum_small {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ)
    (h : ∀ i, Small (u i)) : Small (fun N => ∑ i ∈ s, u i N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa only [sub_self] using const_diff_small 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add_small (h i) ih

/-- An exact polynomial relation forces the same polynomial at the
truncated values to decay faster than every fixed exponential scale. -/
theorem fast_zero (x y : ℝ) (X Y : ℕ → ℝ) (hx : Small (fun N => x - X N))
    (hy : Small (fun N => y - Y N)) (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ)
    (hz : (∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)) = 0) :
    Small (fun N => ∑ r ∈ s, (p r : ℝ) * (X N ^ r.1 * Y N ^ r.2)) := by
  let u (r : ℕ × ℕ) (N : ℕ) :=
    (p r : ℝ) * (x ^ r.1 * y ^ r.2) - (p r : ℝ) * (X N ^ r.1 * Y N ^ r.2)
  have hu (r : ℕ × ℕ) : Small (u r) :=
    mul_diff_small (X := fun _ => (p r : ℝ)) (Y := fun N => X N ^ r.1 * Y N ^ r.2)
      (const_diff_small (p r : ℝ))
      (mul_diff_small (X := fun N => X N ^ r.1) (Y := fun N => Y N ^ r.2)
        (pow_diff_small hx r.1) (pow_diff_small hy r.2))
  intro M
  filter_upwards [sum_small s u hu M] with N hN
  simpa only [u, sum_sub_distrib, hz, zero_sub, abs_neg] using hN

/-- The sum of the absolute errors over a fixed finite set of monomials
retains the same decay. -/
theorem monomial_errors (x y : ℝ) (X Y : ℕ → ℝ) (hx : Small (fun N => x - X N))
    (hy : Small (fun N => y - Y N)) (s : Finset (ℕ × ℕ)) :
    Small (fun N => ∑ r ∈ s, |x ^ r.1 * y ^ r.2 - X N ^ r.1 * Y N ^ r.2|) := by
  apply sum_small s (fun r N => |x ^ r.1 * y ^ r.2 - X N ^ r.1 * Y N ^ r.2|)
  intro r M
  have h := mul_diff_small (X := fun N => X N ^ r.1) (Y := fun N => Y N ^ r.2)
    (pow_diff_small hx r.1) (pow_diff_small hy r.2)
  simpa only [abs_abs] using h M

end Seam

#print axioms Seam.fast_zero
