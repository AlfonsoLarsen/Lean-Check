module
public import PolySeam.Model

@[expose] public section

/-! # Converting consecutive calendar cuts into a power of the height -/

noncomputable section
namespace PolySeam
open Filter Topology

/-- A natural number of radix digits taken from a fixed part of the scale. -/
def margin (b : ℕ) (δ : ℝ) (n : ℕ) : ℕ := ⌊δ * radixScale b n⌋₊

theorem margin_large {b : ℕ} (hb : 1 < b) {δ : ℝ} (hδ : 0 < δ) (e : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ^ e ≤ margin b δ n := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt e hb'
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_lt_const hδ] with n hn h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold margin radixScale
  apply Nat.le_floor
  rw [Nat.cast_pow]
  have hpow := pow_pos (zero_lt_one.trans hb') n
  exact ((div_lt_iff₀ hpow).mp h).le.trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpow.le hn') hδ.le)

theorem margin_mono {b : ℕ} (hb : 1 < b) {δ : ℝ} (hδ : 0 < δ) :
    Monotone (margin b δ) := by
  intro n m hnm
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ hδ.le
  exact mul_le_mul (Nat.cast_le.mpr hnm) (pow_le_pow_right₀ hb'.le hnm)
    (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

private theorem margin_controls_scale {b L n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hL : 2 / δ ≤ (L : ℝ)) (hm : 1 ≤ margin b δ n) :
    n * b ^ n ≤ L * margin b δ n := by
  have hm' : (1 : ℝ) ≤ margin b δ n := by exact_mod_cast hm
  have hs : 0 ≤ radixScale b n := by unfold radixScale; positivity
  have hf : δ * radixScale b n < (margin b δ n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hreal : radixScale b n ≤ (L : ℝ) * (margin b δ n : ℝ) := by
    have hlo := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hL) hs
    have hhi := mul_le_mul_of_nonneg_left (hf.le.trans
      (show (margin b δ n : ℝ) + 1 ≤ 2 * margin b δ n by linarith)) (Nat.cast_nonneg L)
    linarith only [hlo, hhi]
  unfold radixScale at hreal
  exact_mod_cast hreal

private theorem scale_next_block {b t J i : ℕ} (hb : 1 < b) (ht : 1 ≤ t) (hi : i < J) :
    (t + 1 + i) * b ^ (t + 1 + i) ≤ (t * b ^ t) * ((J + 1) * b ^ J) := by
  have h₁ : t + 1 + i ≤ t * (J + 1) := by
    have := Nat.le_mul_of_pos_left J ht
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h₂ := Nat.pow_le_pow_right (Nat.zero_lt_one.trans hb) (show t + 1 + i ≤ t + J by omega)
  rw [pow_add b t J] at h₂
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)

/-- Choose the first admissible scale. The previous scale controls the
entire block of `J` successive cuts. A separate fixed exponent handles the
case when the first admissible scale is the initial one. -/
theorem scale_conversion {b : ℕ} (hb : 1 < b) {δ : ℝ} (hδ : 0 < δ) (J M N : ℕ) :
    ∃ K : ℕ, ∀ H : ℝ, 2 ≤ H → ∃ n : ℕ, N ≤ n ∧ ∀ i : Fin J,
      H ≤ (b : ℝ) ^ margin b δ (n + i.val) ∧
      (b : ℝ) ^ (M * ((n + i.val) * b ^ (n + i.val))) ≤ H ^ K := by
  classical
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨L, hL⟩ := exists_nat_ge (2 / δ)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (margin_large hb hδ 0)
  let n₀ := max (max N T) 1
  have hn₀ : N ≤ n₀ ∧ T ≤ n₀ ∧ 1 ≤ n₀ := by unfold n₀; omega
  let K₁ := M * L * ((J + 1) * b ^ J)
  obtain ⟨K₀, hK₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_ge_atTop ((b : ℝ) ^ (M * ((n₀ + J) * b ^ (n₀ + J)))))).exists
  refine ⟨max K₀ K₁, ?_⟩
  intro H hH
  have hH1 : 1 ≤ H := by linarith
  have hex : ∃ n : ℕ, n₀ ≤ n ∧ H ≤ (b : ℝ) ^ margin b δ n := by
    apply Eventually.exists (f := atTop)
    filter_upwards [eventually_ge_atTop n₀, margin_large hb hδ 1,
      (tendsto_pow_atTop_atTop_of_one_lt hb').eventually (eventually_ge_atTop H)]
      with n hn hm hbig
    rw [pow_one] at hm
    exact ⟨hn, hbig.trans (pow_le_pow_right₀ hb'.le hm)⟩
  let n := Nat.find hex
  have hn : n₀ ≤ n ∧ H ≤ (b : ℝ) ^ margin b δ n := Nat.find_spec hex
  refine ⟨n, hn₀.1.trans hn.1, ?_⟩
  intro i
  refine ⟨hn.2.trans (pow_le_pow_right₀ hb'.le
    (margin_mono hb hδ (Nat.le_add_right n i.val))), ?_⟩
  by_cases heq : n = n₀
  · have hi : n + i.val ≤ n₀ + J := by omega
    have hcost := Nat.mul_le_mul_left M
      (Nat.mul_le_mul hi (Nat.pow_le_pow_right (Nat.zero_lt_one.trans hb) hi))
    exact (pow_le_pow_right₀ hb'.le hcost).trans
      (hK₀.trans ((pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hH _).trans
        (pow_le_pow_right₀ hH1 (le_max_left _ _))))
  let t := n - 1
  have ht : n₀ ≤ t := by unfold t; omega
  have htn : t < n := by unfold t; omega
  have hprev : (b : ℝ) ^ margin b δ t ≤ H :=
    le_of_not_ge fun hge => Nat.find_min hex htn ⟨ht, hge⟩
  have hm : 1 ≤ margin b δ t := by simpa using hT t (hn₀.2.1.trans ht)
  have hscale := margin_controls_scale hδ hL hm
  have hstep := scale_next_block hb (hn₀.2.2.trans ht) i.isLt
  rw [show t + 1 = n by unfold t; omega] at hstep
  have hexp : M * ((n + i.val) * b ^ (n + i.val)) ≤ margin b δ t * K₁ := by
    calc
      _ ≤ M * ((t * b ^ t) * ((J + 1) * b ^ J)) := Nat.mul_le_mul_left _ hstep
      _ ≤ M * ((L * margin b δ t) * ((J + 1) * b ^ J)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hscale)
      _ = _ := by unfold K₁; ring
  refine (pow_le_pow_right₀ hb'.le hexp).trans ?_
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hprev K₁).trans
    (pow_le_pow_right₀ hH1 (le_max_right _ _))

end PolySeam
end

#print axioms PolySeam.margin_large
#print axioms PolySeam.scale_conversion
