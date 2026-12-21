module
public import F.Tails

/-!
Simultaneous choice of coefficients from the failure of a lower bound
on one fixed finite family of monomials.
-/

@[expose] public section

open Filter Topology Height Seam
namespace Fred
noncomputable section

variable {ι : Type} {E : Subfield ℂ} [NumberField E]

def mass (s : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → E) : ℝ :=
  1 + ∑ m ∈ s, logHeight₁ (a m)

lemma one_le_mass (s : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → E) : 1 ≤ mass s a :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)

lemma height_le_mass (s : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → E) {m : ι →₀ ℕ} (hm : m ∈ s) :
    logHeight₁ (a m) ≤ mass s a :=
  (Finset.single_le_sum (f := fun j => logHeight₁ (a j))
    (fun _ _ => zero_le_logHeight₁ _) hm).trans (le_add_of_nonneg_left zero_le_one)

variable [Fintype ι]

def measure (E : Subfield ℂ) [NumberField E] (s : Finset (ι →₀ ℕ)) (v : ι → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a : (ι →₀ ℕ) → E, (∃ m ∈ s, a m ≠ 0) →
    Real.exp (-(C * mass s a)) ≤ ‖∑ m ∈ s, (a m : ℂ) * ∏ i, (v i)^(m i)‖

theorem failure {α : E} (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (s : Finset (ι →₀ ℕ)) (v : ι → ℂ) (bad : ¬ measure E s v) :
    ∃ A : ℕ → ℝ, (∀ i, 1 ≤ A i) ∧
      ∀ (u w : ℕ → ℕ), StrictMono w →
        (∀ k, A (w k) * (k+1 : ℝ) ≤ u k) →
        (∀ k, (u k : ℝ) ≤ A (w k) * (w k + 1 : ℝ)) →
        ∃ a : ℕ → (ι →₀ ℕ) → E, (∀ k, ∃ m ∈ s, a k m ≠ 0) ∧
          (∀ m ∈ s, Tendsto (fun k => logHeight₁ (a k m) / (u k:ℝ)) atTop (𝓝 0)) ∧
          ∀ N : ℕ, ∀ᶠ k in atTop,
            ‖∑ m ∈ s, (a k m : ℂ) * ∏ i, (v i)^(m i)‖ ≤ ‖(α:ℂ)‖ ^ (u k * N) := by
  have hpos := norm_pos_alpha ha
  let b := -Real.log ‖(α:ℂ)‖
  have hb : 0 < b := neg_pos.mpr (Real.log_neg hpos ha1)
  unfold measure at bad
  push Not at bad
  choose p hp hbound using fun i : ℕ =>
    bad (((i:ℝ) + 1)^2 * b) (by positivity)
  let A := fun i => mass s (p i)
  have hA (i) : 1 ≤ A i := one_le_mass s (p i)
  have hA' (i) : 0 < A i := zero_lt_one.trans_le (hA i)
  refine ⟨A,hA,?_⟩
  intro u w hw hlo hhi
  refine ⟨fun k => p (w k), fun k => hp (w k), ?_, ?_⟩
  · intro m hm
    have ht : Tendsto (fun k : ℕ => (k:ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    apply squeeze_zero (fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)) _
      (tendsto_inv_atTop_zero.comp ht)
    intro k
    have hk : 0 < (k:ℝ) + 1 := by positivity
    have hu : 0 < (u k:ℝ) := (mul_pos (hA' _) hk).trans_le (hlo k)
    change logHeight₁ (p (w k) m) / (u k:ℝ) ≤ ((k:ℝ) + 1)⁻¹
    rw [← one_div, div_le_div_iff₀ hu hk, one_mul]
    exact (mul_le_mul_of_nonneg_right (height_le_mass s (p (w k)) hm) hk.le).trans (hlo k)
  · intro N
    filter_upwards [hw.tendsto_atTop.eventually (eventually_ge_atTop N)] with k hk
    refine (hbound (w k)).le.trans ?_
    conv_rhs => rw [← Real.exp_log hpos, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hwN : (N:ℝ) ≤ (w k:ℝ) + 1 :=
      (Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one)
    have h : (u k:ℝ) * N ≤ A (w k) * ((w k:ℝ) + 1)^2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul (hhi k) hwN (Nat.cast_nonneg _) (mul_nonneg
        (hA' _).le (by positivity))
    rw [Nat.cast_mul]
    have hh := mul_le_mul_of_nonneg_right h hb.le
    unfold A b at hh
    unfold b
    linarith only [hh]

end
end Fred
