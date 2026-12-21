module
public import Mathlib
public import Measure
public import ClearLiouville
public import LocalLip

@[expose] public section


/-!
# Adjoining a Liouville number to a pair with a power-law polynomial bound

A rational approximant with denominator b gives, after clearing b^d,
integer coefficients of size at most b^(d+1). We apply the two-variable
measure at the next decimal power and absorb the loss into b^((d+3)*K).
-/

noncomputable section
namespace Seam
open Filter Finset Topology Polynomial

private theorem choose_height (K d b : ℕ) (hb : 10 ≤ b) :
    ∃ H : ℕ, b^(d+1) ≤ 10^H ∧ (10:ℝ)^(K*(H+1)) ≤ (b:ℝ)^((d+3)*K) := by
  let H := Nat.log 10 (b^(d+1)) + 1
  refine ⟨H, (Nat.lt_pow_succ_log_self (by decide : 1 < 10) _).le, ?_⟩
  have hb0 : 0 < b := by omega
  have h10 : 10^(H+1) ≤ b^(d+3) := by
    unfold H
    rw [pow_succ, pow_succ, show d+3 = (d+1)+2 by omega, pow_add b (d+1) 2, sq, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_log_le_self 10 (by positivity)) hb) hb
  rw [Nat.mul_comm K, pow_mul, pow_mul (b:ℝ)]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h10) _

private theorem approximate_near (z : ℝ) (hz : Liouville z) (A : ℝ) (n : ℕ)
    (P : ℝ → Prop) (hP : ∀ᶠ t in 𝓝 z, P t) :
    ∃ (a : ℤ) (b : ℕ), 10 ≤ b ∧ A ≤ (b:ℝ) ∧ P ((a:ℝ)/b) ∧
      |(a:ℝ)/b-z| < 1 / (b:ℝ)^(n+1) := by
  obtain ⟨ε, hε, hP'⟩ := Metric.eventually_nhds_iff.mp hP
  obtain ⟨N, hN⟩ := exists_nat_gt (max A (1/ε))
  obtain ⟨b, ⟨a, _, ha⟩, hb, hb'⟩ := ((hz.frequently_exists_num (n+1)).and_eventually
    ((eventually_ge_atTop 10).and (eventually_ge_atTop N))).exists
  have hb0 : 0 < b := by omega
  have hA := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hb' : (N:ℝ) ≤ b))
  rw [abs_sub_comm] at ha
  refine ⟨a, b, hb, hA.1.le, hP' ?_, ha⟩
  rw [Real.dist_eq]
  refine ha.trans (lt_of_le_of_lt ?_ ((one_div_lt (by positivity : 0 < (b:ℝ)) hε).mpr hA.2))
  apply one_div_le_one_div_of_le (by positivity)
  simpa only [pow_one] using pow_le_pow_right₀
    (by exact_mod_cast (show 1 ≤ b by omega) : 1 ≤ (b:ℝ)) (by omega : 1 ≤ n+1)

private theorem coeff_near (z : ℝ) (hz : Liouville z) (s : Finset (ℕ × ℕ))
    (p : ℕ × ℕ → Polynomial ℤ) (r₀ : ℕ × ℕ) (hp : p r₀ ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in 𝓝 z, aeval t (p r₀) ≠ 0 ∧
      ∀ r ∈ s, |aeval t (p r)| ≤ A := by
  let f := fun r => |aeval z (p r)| + 1
  have hf (r : ℕ × ℕ) (_ : r ∈ s) : 0 ≤ f r := by unfold f; positivity
  refine ⟨∑ r ∈ s, f r, sum_nonneg hf, ?_⟩
  have hn : aeval z (p r₀) ≠ 0 := fun he => hz.transcendental ⟨p r₀, hp, he⟩
  have hne : ∀ᶠ t in 𝓝 z, aeval t (p r₀) ≠ 0 :=
    ((p r₀).continuousAt_aeval (a := z)).tendsto.eventually_ne hn
  apply hne.and
  apply s.finite_toSet.eventually_all.mpr
  intro r hr
  have hlt : |aeval z (p r)| < f r := by unfold f; linarith
  have ht : ∀ᶠ t in 𝓝 z, |aeval t (p r)| < f r :=
    ((p r).continuousAt_aeval (a := z)).tendsto.abs.eventually_lt_const hlt
  exact ht.mono fun _ h => h.le.trans (single_le_sum hf hr)

private theorem budget (b : ℕ) (hb : 0 < b) (d k : ℕ) (C w e : ℝ) (hc : C ≤ b)
    (hwe : |w| ≤ C * |e|) (he : |e| < 1 / (b:ℝ)^(d+k+1)) :
    |(b:ℝ)^d * w| < 1 / (b:ℝ)^k := by
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^d)]
  calc
    _ ≤ (b:ℝ)^d * ((b:ℝ) * |e|) :=
      mul_le_mul_of_nonneg_left (hwe.trans
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))) (by positivity)
    _ < (b:ℝ)^d * ((b:ℝ) * (1 / (b:ℝ)^(d+k+1))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left he (by positivity)) (by positivity)
    _ = 1 / (b:ℝ)^k := by rw [pow_succ, pow_add]; field_simp

/-- An integer polynomial in x, y, z, collected with respect to x, y,
cannot vanish when (x,y) has a fixed-support measure and z is Liouville. -/
theorem liouville_poly (x y z : ℝ) (h : PolyBound x y) (hz : Liouville z)
    (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Polynomial ℤ) (hp : ∃ r ∈ s, p r ≠ 0) :
    (∑ r ∈ s, ((Polynomial.aeval z) (p r) : ℝ) * (x^r.1*y^r.2)) ≠ 0 := by
  intro hzero
  obtain ⟨r₀, hr₀, hp₀⟩ := hp
  obtain ⟨K, hK⟩ := h s
  obtain ⟨d, hd⟩ := clear_poly s p
  obtain ⟨C, _, ε, hε, hLip⟩ := local_lip x y z s p
  obtain ⟨A, _, hA⟩ := coeff_near z hz s p r₀ hp₀
  have hnear : ∀ᶠ t in 𝓝 z, |t-z| < ε :=
    Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun _ ht => by rwa [Real.dist_eq] at ht⟩
  obtain ⟨a, b, hb, hbig, ⟨hclose, hn, hbound⟩, he⟩ :=
    approximate_near z hz (max C A) (d + (d+3)*K) _ (hnear.and hA)
  have hb0 : 0 < b := by omega
  have hC := (max_le_iff.mp hbig).1
  have hAb := (max_le_iff.mp hbig).2
  obtain ⟨P, hP⟩ := hd a b hb0
  obtain ⟨H, hH, hcost⟩ := choose_height K d b hb
  have hsize (r : ℕ × ℕ) (hr : r ∈ s) : (P r).natAbs ≤ 10^H := by
    refine le_trans ?_ hH
    have hcast : ((P r).natAbs : ℝ) ≤ (b:ℝ)^(d+1) := by
      rw [Nat.cast_natAbs, Int.cast_abs, hP r hr, abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^d), pow_succ]
      exact mul_le_mul_of_nonneg_left ((hbound r hr).trans hAb) (by positivity)
    exact_mod_cast hcast
  have hnonzero : P r₀ ≠ 0 := by
    have hpr : (P r₀ : ℝ) ≠ 0 := by
      rw [hP r₀ hr₀]
      exact mul_ne_zero (by positivity) hn
    exact_mod_cast hpr
  have hlower := hK H P hsize ⟨r₀, hr₀, hnonzero⟩
  have hmul : (∑ r ∈ s, (P r : ℝ) * (x^r.1*y^r.2)) =
      (b:ℝ)^d * ∑ r ∈ s, aeval ((a:ℝ)/b) (p r) * (x^r.1*y^r.2) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun r hr => by rw [hP r hr, mul_assoc]
  rw [hmul] at hlower
  have hsmall := hLip ((a:ℝ)/b) hclose
  rw [hzero, sub_zero] at hsmall
  exact (not_lt_of_ge ((one_div_le_one_div_of_le (by positivity) hcost).trans hlower))
    (budget b hb0 d ((d+3)*K) C _ _ hC hsmall he)

end Seam

#print axioms Seam.liouville_poly
