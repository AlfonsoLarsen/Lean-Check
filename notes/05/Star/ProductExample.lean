module

public import Star.Product

/-! The exact floor example. At k=0 and k=1 both floors are one, so the
strictly increasing tail starts at k=2. The two factors are restored below. -/

@[expose] public section
open Filter Topology
namespace Star

theorem product_floor_ratio {s : ℝ} (hs : 1 < s) (d : ℕ) :
    Tendsto (fun k : ℕ => (⌊s^(k+1+d)⌋₊ : ℝ) / ⌊s^(k+d)⌋₊) atTop (𝓝 s) := by
  have hx := (tendsto_pow_atTop_atTop_of_one_lt hs).comp (tendsto_add_atTop_nat d)
  have h0 := zero_lt_one.trans hs
  have ht := ((tendsto_nat_floor_mul_div_atTop h0.le).div
    tendsto_nat_floor_div_atTop one_ne_zero).comp hx
  rw [div_one] at ht
  refine ht.congr (fun k => ?_)
  simp only [Function.comp_apply, Pi.div_apply]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ h0.ne'), show k+1+d = k+d+1 by omega,
    pow_succ']

theorem product_floor_mono : StrictMono (fun k : ℕ => ⌊(3/2 : ℝ)^(k+2)⌋₊) := by
  refine strictMono_nat_of_lt_succ (fun k => Nat.le_floor ?_)
  have h : 2 ≤ (3/2 : ℝ)^(k+2) :=
    le_trans (by norm_num : (2:ℝ) ≤ (3/2:ℝ)^2)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h' := Nat.floor_le (by positivity : 0 ≤ (3/2 : ℝ)^(k+2))
  rw [Nat.cast_succ, show k+1+2 = k+2+1 by omega, pow_succ _ (k+2)]
  linarith

theorem product_half_real_of_goal (goal : ProductGoal)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∏' k, (1 + (1/2 : ℝ) ^ u k)) := by
  have hα : IsAlgebraic ℚ (↑(1 / 2 : ℝ) : ℂ) := by
    simpa using (isAlgebraic_ratCast ℚ (A := ℂ) (1/2))
  have h := product_of_goal goal _ hα (by norm_num)
    (by rw [Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; norm_num) u hu hp r hr hn hl
  have hsum : Summable (fun k => ‖(1/2 : ℝ) ^ u k‖) := by
    simpa only [norm_pow, Function.comp_def] using
      (summable_geometric_of_lt_one (norm_nonneg (1/2 : ℝ))
        (by norm_num)).comp_injective hu.injective
  have hprod := (multipliable_one_add_of_summable
    (f := fun k => (1/2 : ℝ) ^ u k) hsum).hasProd
  apply Seam.controls_real
  have he := (hprod.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  simp only [Complex.ofRealHom_eq_coe] at he
  rw [← he]
  simpa only [Function.comp_def, Complex.ofRealHom_eq_coe, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_pow] using h

theorem product_floor_tail_of_goal (goal : ProductGoal) :
    Transcendental ℚ (∏' k : ℕ, (1 + (1/2 : ℝ) ^ ⌊(3/2 : ℝ)^(k+2)⌋₊)) := by
  refine product_half_real_of_goal goal _ product_floor_mono
    (fun _ => Nat.floor_pos.mpr (one_le_pow₀ (by norm_num))) (3/2) (by norm_num) ?_ ?_
  · rintro ⟨z,hz⟩
    have he : (z:ℚ) * 2 = 3 := (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mp hz
    have hze : z * 2 = 3 := by exact_mod_cast he
    omega
  · simpa using product_floor_ratio (by norm_num : (1:ℝ) < 3/2) 2

theorem product_floor_of_goal (goal : ProductGoal) :
    Transcendental ℚ (∏' k : ℕ, (1 + (1/2 : ℝ) ^ ⌊(3/2 : ℝ)^k⌋₊)) := by
  let f := fun k : ℕ => 1 + (1/2 : ℝ) ^ ⌊(3/2 : ℝ)^k⌋₊
  have hsum : Summable (fun k : ℕ => ‖(1/2 : ℝ) ^ ⌊(3/2 : ℝ)^(k+2)⌋₊‖) := by
    simpa only [norm_pow, Function.comp_def] using
      (summable_geometric_of_lt_one (norm_nonneg (1/2 : ℝ))
        (by norm_num)).comp_injective product_floor_mono.injective
  have hprod := (multipliable_one_add_of_summable
    (f := fun k : ℕ => (1/2 : ℝ) ^ ⌊(3/2 : ℝ)^(k+2)⌋₊) hsum).hasProd
  have he := (HasProd.prod_range_mul (f := f) (k := 2) hprod).tprod_eq
  have hpre : (∏ i ∈ Finset.range 2, f i) = (9/4:ℝ) := by
    have hf : ⌊(3/2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num : (0:ℝ) ≤ 3/2)).mpr (by norm_num)
    norm_num [f, Finset.prod_range_succ, hf]
  rw [hpre] at he
  change Transcendental ℚ (∏' k, f k)
  rw [he]
  intro hh
  have ha : IsAlgebraic ℚ (9/4:ℝ) := by simpa using (isAlgebraic_ratCast ℚ (A := ℝ) (9/4))
  have hp := ha.inv.mul hh
  rw [inv_mul_cancel_left₀ (by norm_num : (9/4:ℝ) ≠ 0)] at hp
  exact product_floor_tail_of_goal goal hp

end Star
