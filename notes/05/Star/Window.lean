module
public import Star.Escape
public import Star.Grid

/-! A grid for the retained rows and the initial order of the next atom. -/

@[expose] public section
open Seam Filter Topology Kepler.Moving Height
namespace Star
noncomputable section

variable {E : Subfield ℂ} [NumberField E] {U : Ultrafilter ℕ} {u : ℕ → ℕ}
  {α : E} {a b L : ℕ}

def Row (g : Frame U u) (α : E) (b L j : ℕ) :=
  ∀ n, Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n (atom U α u j)

def First (g : Frame U u) (α : E) (a b L j : ℕ) :=
  Initial (S g E) (scale U α u (b^(L+1))) (a^j*b^(L+1-j)) (atom U α u j)

lemma row_data (g : Frame U u) (ha : α ≠ 0) (hb : 2 ≤ b)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    {j : ℕ} (hj : j ≤ L+1) :
    First g α a b L j ∧ (j ≤ L → Row g α b L j) := by
  let w := a^j*b^(L+1-j)
  have hb0 : 0 < b := by omega
  have eq : (w:ℝ) / (↑(b^(L+1) : ℕ):ℝ) = ((a:ℝ)/b)^j := by
    unfold w
    push_cast
    rw [div_pow, show (b:ℝ)^(L+1) = (b:ℝ)^j * (b:ℝ)^(L+1-j) by
      rw [← pow_add,Nat.add_sub_of_le hj]]
    exact mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb0.ne'))
  have hs := ratio_steps g.pos hl j
  rw [← eq] at hs
  obtain ⟨c,hc,hn,he⟩ := profile_factor g ha (pow_pos hb0 (L+1)) hs
  change atom U α u j = _ at he
  constructor
  · unfold First
    exact ⟨c, R_le_S g hc, hn, R_le_S g (inv_R g hc), 0, (S g E).zero_mem,
      by simpa only [mul_zero,add_zero] using he⟩
  · intro hj' n
    rw [he]
    exact Approx.weight (dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) _) hc

/-- The first missing coordinate supplies a positive weight prime to b.
One may add the weight of any retained monomial. -/
theorem geom_escape (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (Y : ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ))
    (hw : ∀ {U : Ultrafilter ℕ} (g : Frame U u) (L : ℕ),
      (∀ j ≤ L, Row g α b L j) → (∀ j ≤ L+1, First g α a b L j) →
      ∃ d : ℕ, b ∣ d ∧ ∃ f : Polynomial (H U E), (∀ i, f.coeff i ∈ R g E) ∧
        Initial (S g E) (scale U α u (b^(L+1))) (d+a^(L+1))
          (Seam.mk U Y - f.eval (scale U α u (b^(L+1)) ^ b))) : False := by
  apply escape ha ha1 Y hy
  intro D hD
  obtain ⟨U,g⟩ := default_frame hu hp
  have hb0 : 0 < b := by omega
  have hb' : (0:ℝ) < b := by exact_mod_cast hb0
  have hr : (1:ℝ) < a / (b:ℝ) := (one_lt_div hb').mpr (by exact_mod_cast hab)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((D:ℝ)^2) hr
  rw [div_pow, lt_div_iff₀ (pow_pos hb' N)] at hN
  have hh : D^2 * b^N < a^N := by exact_mod_cast hN
  cases N with
  | zero => simp at hh; omega
  | succ L =>
    obtain ⟨d,hd,f,hf,hi⟩ := hw g L
      (fun _ hj => (row_data g ha hb hl (Nat.le_succ_of_le hj)).2 hj)
      (fun _ hj => (row_data g ha hb hl hj).1)
    refine ⟨U,g,b^L,b,d+a^(L+1),pow_pos hb0 _,hb0,?_,?_,f,hf,?_⟩
    · intro h
      have hba : b ∣ a^(L+1) := (Nat.dvd_add_right hd).mp h
      have h1 : b ∣ 1 := by
        simpa using (hc.symm.pow_right (L+1)).dvd_of_dvd_mul_left
          (show b ∣ a^(L+1)*1 by simpa using hba)
      have := Nat.le_of_dvd Nat.one_pos h1
      omega
    · rw [pow_succ] at hh
      exact lt_of_eq_of_lt (by ring : b * (D^2 * b^L) = D^2 * (b^L*b))
        (hh.trans_le (Nat.le_add_left _ _))
    · rwa [← pow_succ']

omit [NumberField E] in
lemma first_next (g : Frame U u) (h : First g α a b L (L+1)) :
    Initial (S g E) (scale U α u (b^(L+1))) (a^(L+1)) (atom U α u (L+1)) := by
  simpa [First] using h

omit [NumberField E] in
/-- Normalize the residual by any known initial monomial. -/
lemma initial_ratio (g : Frame U u) {X : H U E} {w : ℕ}
    {y x : ℕ → E} {z : ℂ}
    (hl : Tendsto (fun k => ((y k / x k : E) : ℂ)) atTop (𝓝 z)) (hz : z ≠ 0)
    (hx : ∀ k, x k ≠ 0)
    (hi : Initial (S g E) X w (Seam.mk U x)) :
    Initial (S g E) X w (Seam.mk U y) := by
  obtain ⟨hm,hin,hne⟩ := unit_lim g hl hz
  have he : Seam.mk U (fun k => y k / x k) * Seam.mk U x = Seam.mk U y := by
    rw [← map_mul]
    apply congrArg (Seam.mk U)
    funext k
    exact div_mul_cancel₀ _ (hx k)
  rw [← he]
  exact initial_mul hi hm hin hne

end
end Star
