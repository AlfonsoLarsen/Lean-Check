module

public import Seam.Rectangle
public import Seam.Scale

/-! # Especialización del resto de una ventana rectangular -/

@[expose] public section
open Filter Topology

namespace Seam

private theorem slow_of_factor {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ}
    (g : Frame U u) {f y : ℕ → E} (hf : slow U u f) (C : ℝ)
    (hy : ∀ᶠ k in atTop, ‖(y k : ℂ)‖ ≤ |C| * (‖(f k : ℂ)‖ + 1)) :
    slow U u y := by
  intro ε he
  filter_upwards [hy.filter_mono g.up, hf _ (half_pos he),
    const_bound g (2 * |C|) (half_pos he)] with k hk hf' hC
  let M := Real.exp (ε / 2 * (u k : ℝ))
  have hone : 1 ≤ M := Real.one_le_exp_iff.mpr
    (mul_nonneg (half_pos he).le (Nat.cast_nonneg _))
  have hconst : 2 * |C| ≤ M :=
    hC.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc
    _ ≤ |C| * (M + M) := hk.trans (mul_le_mul_of_nonneg_left (add_le_add hf' hone) (abs_nonneg _))
    _ = 2 * |C| * M := by ring
    _ ≤ M * M := mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le
    _ = _ := by unfold M; rw [← Real.exp_add, ← add_mul, add_halves]

private theorem normalized_rem_bound {E : Subfield ℂ} {α x : E} {u : ℕ → ℕ}
    (ha : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1) {a b J d W k : ℕ} (hw : W < a^J)
    (hd : W < d*b^J) {C : ℝ}
    (hx : ‖(x : ℂ)‖ ≤ C * (‖(α : ℂ)‖ ^ u (k+J) + ‖(α : ℂ)‖ ^ (d * u k))) :
    ‖((x / (α ^ (u k / b^J))^(W+1) : E) : ℂ)‖ ≤
      |C| * (‖(factor α u a b J J k : ℂ)‖ + 1) := by
  let t := ‖(α : ℂ)‖
  let m := u k / b^J
  have ht : 0 < t := norm_pos_alpha ha
  have hw' : (W+1)*m ≤ a^J * m := Nat.mul_le_mul_right m hw
  have hd' : (W+1)*m ≤ d * u k := by
    apply (Nat.mul_le_mul_right m hd).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left d (Nat.mul_div_le _ _)
  have h₁ : t ^ u (k+J) / t ^ ((W+1)*m) ≤ t ^ u (k+J) / t ^ (a^J*m) :=
    div_le_div_of_nonneg_left (pow_nonneg ht.le _) (pow_pos ht _)
      (pow_le_pow_of_le_one ht.le ha1.le hw')
  have h₂ : t ^ (d * u k) / t ^ ((W+1)*m) ≤ 1 :=
    div_le_one_of_le₀ (pow_le_pow_of_le_one ht.le ha1.le hd') (pow_nonneg ht.le _)
  simp only [factor, Nat.sub_self, pow_zero, mul_one, Subfield.coe_div, val_pow,
    norm_div, norm_pow]
  rw [← pow_mul, Nat.mul_comm (u k / b^J)]
  have hx' := hx.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (add_nonneg (pow_nonneg ht.le _) (pow_nonneg ht.le _)))
  apply (div_le_div_of_nonneg_right hx' (pow_nonneg ht.le _)).trans
  rw [mul_div_assoc, add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg _)

/-- Si el peso observado está estrictamente dentro de ambas fronteras, el resto
es divisible por una potencia más de la escala, con cociente subexponencial. -/
theorem scaled_rem {E : Subfield ℂ} [NumberField E] {U : Ultrafilter ℕ}
    {α s : E} {u : ℕ → ℕ} {z : ℕ → E} {c : ℕ → ℕ → E}
    (g : Frame U u) (h : Bounds α s u z c) (ha : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {a b J d W : ℕ} (hb : 2 ≤ b)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (hJ : 0 < J) (hw : W < a^J) (hd : W < d*b^J) :
    Kepler.Moving.Scaled (S g E) (scale U α u (b^J)) (W+1)
      (mk U (part s z) - ∑ p ∈ box J d, mk U (summand α u c p)) := by
  let R₀ : ℕ → E := part s z - ∑ p ∈ box J d, summand α u c p
  let x (k : ℕ) := α ^ (u k / b^J)
  let y (k : ℕ) := R₀ k / (x k)^(W+1)
  obtain ⟨C,hC⟩ := rectangle h ha1 g.mono J d
  have hf : slow U u (factor α u a b J J) :=
    (mem_S g).mp (R_le_S g (factor_R g ha hb hl hJ le_rfl))
  refine ⟨mk U y, (mem_S g).mpr (slow_of_factor g hf C ?_), ?_⟩
  · filter_upwards [hC] with k hk
    simp only [y, R₀, x, Pi.sub_apply, Finset.sum_apply]
    exact normalized_rem_bound ha ha1 hw hd hk
  · rw [← map_sum, ← map_sub]
    change mk U R₀ = (mk U x)^(W+1) * mk U y
    rw [← map_pow, ← map_mul]
    apply congrArg (mk U)
    funext k
    simp only [Pi.mul_apply, Pi.pow_apply, y]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ ha))).symm

end Seam
