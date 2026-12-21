module

public import AI.ManyFinish
public import AI.Independence
public import Star.ProductExample

/-! A concrete realization of the hypotheses for the two families.
The tail starts at exponent index two, since the first two floors are both one. -/

@[expose] public section
namespace SeamAI
open Filter Topology
noncomputable section

def floorU (k : ℕ) : ℕ := ⌊(3/2 : ℝ)^(k+2)⌋₊

lemma floorU_strictMono : StrictMono floorU := Star.product_floor_mono

lemma floorU_pos (k : ℕ) : 0 < floorU k :=
  Nat.floor_pos.mpr (one_le_pow₀ (by norm_num))

lemma floorU_limit : Tendsto (fun k => (floorU (k+1) : ℝ) / floorU k)
    atTop (𝓝 ((3/2 : ℚ) : ℝ)) := by
  simpa [floorU] using Star.product_floor_ratio (by norm_num : (1:ℝ) < 3/2) 2

lemma floorU_noninteger : ¬ ∃ z : ℤ, (z : ℚ) = 3/2 := by
  rintro ⟨z,hz⟩
  have he : (z:ℚ) * 2 = 3 := (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mp hz
  have hze : z * 2 = 3 := by exact_mod_cast he
  omega

lemma floor_half_alg : IsAlgebraic ℚ (1 / 2 : ℂ) := by
  simpa using (isAlgebraic_ratCast ℚ (A := ℂ) (1/2))

lemma floor_half_norm : ‖(1/2 : ℂ)‖ < 1 := by norm_num [norm_div]

theorem floor_moment_summable (s : ℕ) :
    Summable (fun k => (floorU k : ℂ)^s * ((1/2 : ℂ)^floorU k / (1-(1/2 : ℂ)^floorU k))) :=
  moment_summable _ floor_half_alg (by norm_num) floor_half_norm _ floorU_strictMono floorU_pos s

theorem floor_control (core : ManyCore) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (moment (1/2 : ℂ) (fun k : ℕ => ⌊(3/2 : ℝ)^(k+2)⌋₊)) :=
  all_of_core core floor_half_alg (by norm_num) floor_half_norm floorU_strictMono floorU_pos
    (3/2) (by norm_num) floorU_noninteger floorU_limit

lemma floor_positive_sign : ∃ᶠ k : ℕ in atTop, (-1 : ℂ)^k = 1 := by
  apply frequently_atTop.mpr
  intro k
  exact ⟨2*k,by omega, (show Even (2*k) from ⟨k,by omega⟩).neg_one_pow⟩

lemma floor_negative_sign : ∃ᶠ k : ℕ in atTop, (-1 : ℂ)^k = -1 := by
  apply frequently_atTop.mpr
  intro k
  exact ⟨2*k+1,by omega, (show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow⟩

theorem floor_product_converges :
    Multipliable (fun k => 1 + (1/2 : ℂ)^floorU k) :=
  signs_multipliable floor_half_norm floorU_strictMono

theorem floor_signed_summable :
    Summable (fun k => (-1 : ℂ)^k * (1/2 : ℂ)^floorU k *
      ∏ i ∈ Finset.range k, (1 + (1/2 : ℂ)^floorU i)) :=
  signs_summable (σ := fun k => (-1 : ℂ)^k) floor_half_norm floorU_strictMono
    (neg_one_pow_eq_or ℂ)

theorem floor_signs_control :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![∏' k, (1 + (1/2 : ℂ)^floorU k),
        ∑' k, (-1 : ℂ)^k * (1/2 : ℂ)^floorU k *
          ∏ i ∈ Finset.range k, (1 + (1/2 : ℂ)^floorU i)] :=
  signs_algebraic_independent (σ := fun k => (-1 : ℂ)^k)
    floor_half_alg (by norm_num) floor_half_norm floorU_strictMono floorU_pos
    (3/2) (by norm_num) floorU_noninteger floorU_limit (neg_one_pow_eq_or ℂ)
    floor_positive_sign floor_negative_sign

end
end SeamAI
