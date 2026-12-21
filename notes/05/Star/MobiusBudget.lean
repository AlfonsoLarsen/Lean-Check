module
public import Star.Mobius

/-! Linear growth of heights for homographic recursions.
Writing a non-affine map as an affine map of a reciprocal counts the
incoming height only once, even for growth ratios below two. -/

@[expose] public section
open Seam Filter Topology Height
namespace Star
noncomputable section
variable {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ}
  {α : E} {a b : ℕ} {c δ τ : ℂ}

lemma mobius_height {A B C D Y : E} {M : ℝ}
    (hA : logHeight₁ A ≤ M) (hB : logHeight₁ B ≤ M)
    (hC : logHeight₁ C ≤ M) (hD : logHeight₁ D ≤ M)
    (h : C*Y+D ≠ 0) :
    logHeight₁ ((A*Y+B)/(C*Y+D)) ≤
      logHeight₁ Y + 8*M + 3*(totalWeight E : ℝ) * Real.log 2 := by
  have hd (a b : E) : logHeight₁ (a/b) ≤ logHeight₁ a + logHeight₁ b := by
    rw [div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  by_cases hC0 : C = 0
  · rw [hC0, zero_mul, zero_add]
    have hcost := mul_nonneg (Nat.cast_nonneg (α := ℝ) (totalWeight E))
      (Real.log_nonneg one_le_two)
    linarith only [hA,hB,hD,(zero_le_logHeight₁ A).trans hA,hcost,
      hd (A*Y+B) D, logHeight₁_add_le (A*Y) B, logHeight₁_mul_le A Y]
  have he : (A*Y+B)/(C*Y+D) = A/C+(B-A/C*D)/(C*Y+D) := by
    rw [div_eq_iff h, add_mul, div_mul_cancel₀ _ h, mul_add, ← mul_assoc, div_mul_cancel₀ _ hC0]
    ring
  rw [he]
  linarith only [hA,hB,hC,hD,hd A C,logHeight₁_mul_le (A/C) D,
    logHeight₁_sub_le B (A/C*D),logHeight₁_mul_le C Y,logHeight₁_add_le (C*Y) D,
    hd (B-A/C*D) (C*Y+D),logHeight₁_add_le (A/C) ((B-A/C*D)/(C*Y+D))]

omit [NumberField E] in
lemma mobius_reverse {A B C D Y Z : E}
    (h : Y = (A*Z+B)/(C*Z+D)) (hd : A*D-B*C ≠ 0) (ht : C*Z+D ≠ 0) :
    -C*Y+A ≠ 0 ∧ Z = (D*Y + (-B))/(-C*Y+A) := by
  have he := (eq_div_iff ht).mp h
  have hn : -C*Y+A ≠ 0 := by
    intro h0
    apply hd
    linear_combination (C*Z+D)*h0 + C*he
  refine ⟨hn, (eq_div_iff hn).mpr ?_⟩
  linear_combination -he

lemma mobius_budget {r : ℝ} (hr : 1 < r) (hp : ∀ i, 0 < u i)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r))
    (Y A B C D : ℕ → E)
    (hrec : ∀ k, Y k = (A k * Y (k+1) + B k) / (C k * Y (k+1) + D k))
    (hd : Tendsto (fun k => ((A k * D k - B k * C k : E) : ℂ)) atTop (𝓝 δ))
    (hd0 : δ ≠ 0)
    (ht : Tendsto (fun k => ((C k * Y (k+1) + D k : E) : ℂ)) atTop (𝓝 τ))
    (ht0 : τ ≠ 0)
    {M : ℝ} (hm : 0 ≤ M)
    (hmx : ∀ᶠ k in atTop, logHeight₁ (A k) ≤ M*u k ∧ logHeight₁ (B k) ≤ M*u k ∧
      logHeight₁ (C k) ≤ M*u k ∧ logHeight₁ (D k) ≤ M*u k) :
    ∃ H : ℝ, 0 < H ∧ ∀ k, logHeight₁ (Y k) ≤ H * (u k : ℝ) := by
  obtain ⟨M',hM'⟩ := Kepler.Plan.masa_prefijo hp hr hl
  obtain ⟨n,h⟩ := eventually_atTop.mp
    ((hd.eventually_ne hd0).and ((ht.eventually_ne ht0).and hmx))
  let L := 3*(totalWeight E : ℝ) * Real.log 2
  let T := 8*M + L
  have hL : 0 ≤ L := mul_nonneg (by positivity) (Real.log_nonneg one_le_two)
  have hT : 0 ≤ T := add_nonneg (by positivity) hL
  have step (k : ℕ) (hk : n ≤ k) : logHeight₁ (Y (k+1)) ≤ logHeight₁ (Y k) + T*u k := by
    obtain ⟨hi,hj,hA,hB,hC,hD⟩ := h k hk
    obtain ⟨hf,he⟩ := mobius_reverse (hrec k)
      (fun e => hi (by rw [e, Subfield.coe_zero])) (fun e => hj (by rw [e, Subfield.coe_zero]))
    have hnB : logHeight₁ (-B k) ≤ M*u k := by rwa [logHeight₁_neg]
    have hnC : logHeight₁ (-C k) ≤ M*u k := by rwa [logHeight₁_neg]
    have hk' : (1:ℝ) ≤ u k := by exact_mod_cast hp k
    rw [he]
    apply (mobius_height hD hnB hnC hA hf).trans
    change logHeight₁ (Y k) + 8*(M*u k) + L ≤ _
    unfold T
    linarith only [le_mul_of_one_le_right hL hk']
  let A0 := ∑ i ∈ Finset.range (n+1), logHeight₁ (Y i)
  have hA0 : 0 ≤ A0 := Finset.sum_nonneg (fun _ _ => zero_le_logHeight₁ _)
  have pref (k : ℕ) : logHeight₁ (Y k) ≤ A0 + T * (∑ i ∈ Finset.range k, (u i : ℝ)) := by
    by_cases hk : k ≤ n
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact Finset.single_le_sum (f := fun i => logHeight₁ (Y i))
        (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hn : n ≤ k := by omega
    clear hk
    induction k, hn using Nat.le_induction with
    | base =>
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact Finset.single_le_sum (f := fun i => logHeight₁ (Y i))
        (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    | succ k hk ih =>
      rw [Finset.sum_range_succ,mul_add,← add_assoc]
      exact (step k hk).trans (add_le_add ih le_rfl)
  refine ⟨A0+1+T*M', by positivity, fun k => (pref k).trans ?_⟩
  rw [add_mul (A0+1),mul_assoc T]
  exact add_le_add ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hp k)))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hM' k) hT)

theorem mobius_obstruction (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (Y A B C D : ℕ → E)
    (hrec : ∀ k, Y k = (A k * Y (k+1) + B k) / (C k * Y (k+1) + D k))
    (hlim : Tendsto (fun k => ((Y k / α^(u k) : E) : ℂ)) atTop (𝓝 c))
    (h0 : c ≠ 0)
    (hd : Tendsto (fun k => ((A k * D k - B k * C k : E) : ℂ)) atTop (𝓝 δ))
    (hd0 : δ ≠ 0)
    (ht : Tendsto (fun k => ((C k * Y (k+1) + D k : E) : ℂ)) atTop (𝓝 τ))
    (ht0 : τ ≠ 0)
    {M : ℝ} (hm : 0 ≤ M)
    (hmx : ∀ᶠ k in atTop, logHeight₁ (A k) ≤ M*u k ∧ logHeight₁ (B k) ≤ M*u k ∧
      logHeight₁ (C k) ≤ M*u k ∧ logHeight₁ (D k) ≤ M*u k)
    (hA : OnGrid u α b A) (hB : OnGrid u α b B)
    (hC : OnGrid u α b C) (hD : OnGrid u α b D) : False := by
  have hr : 1 < (a:ℝ)/b := (one_lt_div (by exact_mod_cast (show 0 < b by omega))).mpr
    (by exact_mod_cast hab)
  exact mobius_escape hab hb hc hu hp hl ha ha1 Y A B C D hrec
    (mobius_budget hr hp hl Y A B C D hrec hd hd0 ht ht0 hm hmx)
    hlim h0 hd hd0 ht ht0 hA hB hC hD

end
end Star
