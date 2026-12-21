module

public import F.Tails
public import Mathlib

/-! Example with unbounded coefficients, outside every linear Mahler equation,
and a telescoping control showing why a height restriction is relevant. -/

@[expose] public section

open Filter Topology Height PowerSeries

namespace Fred
open scoped Classical
noncomputable section

/-- The coefficients 2^(n²) have sublinear logarithmic height on every geometric scale. -/
theorem square_height (E : Subfield ℂ) [NumberField E] {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => logHeight₁ ((2:E) ^ (n^2)) / (d:ℝ)^n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (show (1:ℝ) < d by exact_mod_cast (show 1 < d from hd))).mul_const (logHeight₁ (2:E))
  simpa only [zero_mul, logHeight₁_pow, Nat.cast_pow, mul_div_right_comm] using h

/-- The geometric-support formal series with coefficient 2^(n²) at d^n. -/
def square_series (d : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun m => if h : ∃ n, m = d^n then (2:ℂ)^(Nat.find h ^ 2) else 0)

theorem square_coeff {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    coeff (d^n) (square_series d) = (2:ℂ)^(n^2) := by
  have h : ∃ j, d ^ n = d ^ j := ⟨n,rfl⟩
  rw [square_series,coeff_mk,dite_eq_left h]
  have hj : n = Nat.find h := Nat.pow_right_injective hd (Nat.find_spec h)
  rw [← hj]

private lemma square_expanded {d m p : ℕ} (hp : p ≠ 0)
    (h : coeff m (expand p hp (square_series d)) ≠ 0) :
    ∃ j : ℕ, m = p*d^j ∧ coeff m (expand p hp (square_series d)) = (2:ℂ)^(j^2) := by
  rw [coeff_expand] at h ⊢
  split_ifs at h ⊢ with hdiv
  · rw [square_series, coeff_mk] at h ⊢
    split_ifs at h ⊢ with hs
    · exact ⟨Nat.find hs, by rw [← Nat.find_spec hs, Nat.mul_div_cancel' hdiv], rfl⟩
    · exact (h rfl).elim
  · exact (h rfl).elim

private lemma coef_poly_mul (P : Polynomial ℂ) (F : PowerSeries ℂ) {n : ℕ}
    (h : P.natDegree ≤ n) :
    coeff n ((P : PowerSeries ℂ) * F) =
      ∑ s ∈ P.support, P.coeff s * coeff (n-s) F := by
  rw [coeff_mul]
  simp only [Polynomial.coeff_coe]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * coeff j F)]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans h))
  · intro i _ hi
    rw [not_not.mp (mt Polynomial.mem_support_iff.mpr hi), zero_mul]

private lemma higher_collision {d q a i t s n k : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q)
    (hi : a ≤ i) (hn : k+1 ≤ n) (ht : t < q^a*d^(k+1))
    (he : q^a*d^(k+1)+t-s = q^i*d^n) : i = a ∧ s = t := by
  let x := q^a*d^(k+1)
  let y := q^i*d^n
  have hx : 0 < x := Nat.zero_lt_of_lt ht
  have hy : 0 < y := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hxy : x ∣ y := Nat.mul_dvd_mul (pow_dvd_pow q hi) (pow_dvd_pow d hn)
  obtain ⟨b,hb⟩ := hxy
  change x+t-s = y at he
  have hb1 : b = 1 := by
    by_contra hb1
    have hb0 : b ≠ 0 := by intro hz; rw [hz,mul_zero] at hb; omega
    have h2 : x*2 ≤ x*b := Nat.mul_le_mul_left _ (by omega)
    change t < x at ht
    omega
  rw [hb1,mul_one] at hb
  refine ⟨?_,by omega⟩
  by_contra hne
  have hlt : x < y := Nat.mul_lt_mul_of_lt_of_le
    (pow_right_strictMono₀ (show 1 < q from hq) (show a < i by omega))
    (Nat.pow_le_pow_right (by omega) hn) (pow_pos (by omega) _)
  omega

private lemma lower_ratio (k n : ℕ) (hn : n ≤ k) :
    ‖(2:ℂ)^(n^2) / (2:ℂ)^((k+1)^2)‖ ≤ ((2:ℝ)^k)⁻¹ := by
  rw [norm_div,norm_pow,norm_pow,Complex.norm_ofNat]
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

private lemma norm_limit {d q a i : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hi : a ≤ i)
    (t s : ℕ) :
    Tendsto (fun k : ℕ => coeff (q^a*d^(k+1)+t-s)
      (expand (q^i) (pow_ne_zero _ (by omega)) (square_series d)) / (2:ℂ)^((k+1)^2)) atTop
      (𝓝 (if i = a ∧ s = t then 1 else 0)) := by
  split_ifs with ha
  · obtain ⟨rfl,rfl⟩ := ha
    apply tendsto_const_nhds.congr
    intro k
    rw [Nat.add_sub_cancel, coeff_expand_mul, square_coeff hd, div_self (by positivity)]
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
    filter_upwards [eventually_ge_atTop t] with k hk
    have ht : t < q^a*d^(k+1) := by
      apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
      exact (show t < k+1 by omega).trans_le
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hd _))
    by_cases hc : coeff (q^a*d^(k+1)+t-s)
        (expand (q^i) (pow_ne_zero _ (by omega)) (square_series d)) = 0
    · rw [hc,zero_div,norm_zero]; exact inv_nonneg.mpr (by positivity)
    obtain ⟨n,he,he'⟩ := square_expanded _ hc
    rw [he']
    exact lower_ratio k n (by
      by_contra! hnk
      exact ha (higher_collision hd hq hi hnk ht he))

private lemma poly_limit {d q a i : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q)
    (P : Polynomial ℂ) (hi : P ≠ 0 → a ≤ i) (t : ℕ) :
    Tendsto (fun k : ℕ => coeff (q^a*d^(k+1)+t)
      ((P : PowerSeries ℂ) * expand (q^i) (pow_ne_zero _ (by omega)) (square_series d)) /
        (2:ℂ)^((k+1)^2)) atTop (𝓝 (if i = a then P.coeff t else 0)) := by
  by_cases h : P = 0
  · subst P; simp
  let y (s) := if i = a ∧ s = t then (1:ℂ) else 0
  have hsum := tendsto_finsetSum (a := fun s => P.coeff s * y s) P.support
    (f := fun s k => P.coeff s * (coeff (q^a*d^(k+1)+t-s)
      (expand (q^i) (pow_ne_zero _ (by omega)) (square_series d)) / (2:ℂ)^((k+1)^2)))
    (fun s _ => (norm_limit hd hq (hi h) t s).const_mul _)
  have he : (∑ s ∈ P.support, P.coeff s * y s) = if i = a then P.coeff t else 0 := by
    by_cases hie : i = a
    · rw [Finset.sum_eq_single t]
      · simp [y,hie]
      · intro s _ hs; simp [y,hs]
      · intro ht; simp [not_not.mp (mt Polynomial.mem_support_iff.mpr ht)]
    · simp [y,hie]
  rw [he] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop P.natDegree] with k hk
  have hk' : P.natDegree ≤ q^a*d^(k+1)+t := by
    apply le_add_right
    apply le_trans _ (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
    exact (show P.natDegree < k+1 by omega).le.trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hd _))
  rw [coef_poly_mul P _ hk', Finset.sum_div]
  simp only [mul_div_assoc]

/-- Outside every Mahler class, even with an inhomogeneous polynomial term.
For a rational function equation, first clear the denominators. -/
theorem square_non_mahler {d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q)
    (I : Finset ℕ) (P : ℕ → Polynomial ℂ) (hP : ∃ i ∈ I, P i ≠ 0)
    (R : Polynomial ℂ) :
    (∑ i ∈ I, (P i : PowerSeries ℂ) *
      expand (q^i) (pow_ne_zero _ (by omega)) (square_series d)) ≠ (R : PowerSeries ℂ) := by
  intro he
  let J := I.filter fun i => P i ≠ 0
  have hJ : J.Nonempty := by
    obtain ⟨i,hi,h⟩ := hP
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,h⟩⟩
  let a := J.min' hJ
  obtain ⟨ha,hpa⟩ := Finset.mem_filter.mp (J.min'_mem hJ)
  let t := (P a).natDegree
  have h := tendsto_finsetSum (a := fun i => if i = a then (P i).coeff t else 0) I
    (f := fun i k => coeff (q^a*d^(k+1)+t)
      ((P i : PowerSeries ℂ) * expand (q^i) (pow_ne_zero _ (by omega)) (square_series d)) /
        (2:ℂ)^((k+1)^2))
    (fun i hi => poly_limit hd hq (P i)
      (fun hpi => J.min'_le i (Finset.mem_filter.mpr ⟨hi,hpi⟩)) t)
  rw [Finset.sum_ite_eq', ite_eq_left ha] at h
  have hz : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 ((P a).coeff t)) := by
    apply h.congr'
    filter_upwards [eventually_ge_atTop R.natDegree] with k hk
    have hk' : R.natDegree < q^a*d^(k+1)+t := by
      apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
      apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
      exact (show R.natDegree < k+1 by omega).trans_le
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hd _))
    rw [← Finset.sum_div, ← map_sum, he, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt hk', zero_div]
  have hne : (P a).coeff t ≠ 0 :=
    Polynomial.coeff_natDegree.trans_ne (Polynomial.leadingCoeff_ne_zero.mpr hpa)
  exact hne (tendsto_nhds_unique hz tendsto_const_nhds)

/-- The sublinear-height condition cannot be discarded for arbitrary coefficients. -/
theorem telescope_two {E : Subfield ℂ} (α : E) (h : ‖(α:ℂ)‖ < 1) :
    value α 2 (fun n => 1 - α^(2^n)) = (α : ℂ) := by
  let f := fun n : ℕ => (α : ℂ)^(2^n)
  have hs : Summable f := (summable_geometric_of_norm_lt_one h).comp_injective
    (Nat.pow_right_injective (by decide : 2 ≤ 2))
  have hs' : Summable (fun n => f (n+1)) := hs.comp_injective (fun _ _ he => Nat.succ.inj he)
  have hstep (n : ℕ) : (((1 - α^(2^n)) * α^(2^n) : E) : ℂ) = f n - f (n+1) := by
    unfold f
    simp only [Subfield.coe_mul,Subfield.coe_sub,Subfield.coe_one,Seam.val_pow,pow_succ 2 n,
      pow_mul, pow_two]
    ring
  rw [value]
  simp_rw [hstep]
  rw [hs.tsum_sub hs',hs.tsum_eq_zero_add, add_sub_cancel_right]
  simp [f]


theorem telescope_height {E : Subfield ℂ} [NumberField E] (α : E) :
    Tendsto (fun n : ℕ => logHeight₁ (1 - α^(2^n)) / (2 : ℝ)^n)
      atTop (𝓝 (logHeight₁ α)) := by
  let C : ℝ := totalWeight E * Real.log 2
  have h : Tendsto (fun n : ℕ => C / (2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hi := h.const_add (logHeight₁ α)
  have lo := h.const_sub (logHeight₁ α)
  rw [add_zero] at hi
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro n
    have hlow := logHeight₁_sub_le (1:E) (1 - α^(2^n))
    rw [sub_sub_cancel, logHeight₁_one, add_zero, logHeight₁_pow,
      Nat.cast_pow, Nat.cast_ofNat] at hlow
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    unfold C; linarith
  · intro n
    have hup := logHeight₁_sub_le (1:E) (α^(2^n))
    rw [logHeight₁_one, add_zero, logHeight₁_pow, Nat.cast_pow, Nat.cast_ofNat] at hup
    rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (by positivity)]
    unfold C; linarith

/-- The normalized heights have a strictly positive limit, although each coefficient
is nonzero and the sum telescopes to the algebraic value α. -/
theorem telescope_sharp {E : Subfield ℂ} [NumberField E] (α : E) (ha : α ≠ 0)
    (h : ‖(α:ℂ)‖ < 1) :
    (∀ n : ℕ, 1 - α^(2^n) ≠ 0) ∧
    value α 2 (fun n => 1 - α^(2^n)) = (α : ℂ) ∧
    0 < logHeight₁ α ∧
    Tendsto (fun n : ℕ => logHeight₁ (1 - α^(2^n)) / (2 : ℝ)^n) atTop (𝓝 (logHeight₁ α)) := by
  refine ⟨?_, telescope_two α h,
    (neg_pos.mpr (Real.log_neg (Seam.norm_pos_alpha ha) h)).trans_le
      (Seam.neg_log_norm_le_height ha), telescope_height α⟩
  intro n hn
  have hn' := congrArg (fun x : E => ‖(x:ℂ)‖) (sub_eq_zero.mp hn)
  simp only [Seam.val_pow, Subfield.coe_one, norm_one, norm_pow] at hn'
  exact (pow_lt_one₀ (norm_nonneg (α:ℂ)) h (by positivity : (2:ℕ)^n ≠ 0)).ne hn'.symm

#print axioms square_height
#print axioms square_coeff
#print axioms square_non_mahler
#print axioms telescope_two
#print axioms telescope_height
#print axioms telescope_sharp
end
end Fred
