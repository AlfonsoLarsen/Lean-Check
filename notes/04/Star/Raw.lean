module
public import Star.Certificate

/-! Cross-terms can be entered as actual monomials in one algebraic base.
Polynomial, product and neighbor labels are just names for a finite family. -/
@[expose] public section
open Seam Filter Topology Kepler.Moving Height
namespace Star
noncomputable section
variable {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ} {α : E}

lemma fitted_shift (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (ha : α ≠ 0) {w d : ℕ} (hd : 0 < d) (m : ℕ → ℕ) (c : ℕ → E)
    (hc : (Set.range c).Finite)
    (hl : Tendsto (fun k => (m k : ℝ) / u k) atTop (𝓝 ((w:ℝ)/d)))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, logHeight₁ (c k * α^(m k) / (α^(u k / d))^w) ≤ ε * (u k:ℝ) := by
  by_contra hf
  let H := fun k => c k * α^(m k) / (α^(u k / d))^w
  let l := (atTop : Filter ℕ) ⊓ 𝓟 {k | ¬logHeight₁ (H k) ≤ ε * (u k:ℝ)}
  have : l.NeBot := frequently_iff_neBot.mp (show ∃ᶠ k in atTop,
    ¬logHeight₁ (H k) ≤ ε * (u k:ℝ) by exact not_eventually.mp hf)
  let U := Ultrafilter.of l
  have hle : (U : Filter ℕ) ≤ l := Ultrafilter.of_le _
  let g : Frame U u := ⟨hle.trans inf_le_left,hu,hp⟩
  obtain ⟨v,hv,_,hv'⟩ := profile_factor g ha hd hl
  have heq : Seam.mk U H = Seam.mk U c * v := by
    apply mul_left_cancel₀ (pow_ne_zero w (scale_ne (U:=U) (u:=u) ha d))
    rw [mul_left_comm _ (Seam.mk U c), ← hv']
    unfold scale
    rw [← map_pow, ← map_mul, ← map_mul]
    apply congrArg (Seam.mk U)
    funext k
    exact mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ ha))
  have hh : Seam.mk U H ∈ R g E := heq.symm ▸ (R g E).mul_mem (finite_R g hc) hv
  have hv0 : ∀ᶠ k in (U : Filter ℕ), ¬logHeight₁ (H k) ≤ ε * (u k:ℝ) :=
    (show ∀ᶠ k in l, ¬logHeight₁ (H k) ≤ ε * (u k:ℝ) from
      eventually_inf_principal.mpr (Eventually.of_forall fun _ hx => hx)).filter_mono hle
  obtain ⟨_,h1,h2⟩ := (hv0.and ((mem_R g).mp hh ε he)).exists
  exact h1 h2

/-- Unnormalized finite data. No artificial floor shift has to be
supplied by the user of the theorem. The same weight may occur many times. -/
def Raw (α : E) (u : ℕ → ℕ) (Y : ℕ → E) (D : ℕ) : Prop :=
  ∃ (q t W : ℕ) (I : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℕ)
    (m : ℕ × ℕ → ℕ → ℕ) (c : ℕ × ℕ → ℕ → E) (C : ℝ),
    0 < q ∧ 0 < t ∧ ¬ t ∣ W ∧
    (∀ i ∈ I, ¬ t ∣ w i → t*(D^2*q) < w i) ∧
    (∀ i ∈ I, (Set.range (c i)).Finite ∧ Tendsto (fun k => (m i k : ℝ) / u k)
      atTop (𝓝 ((w i:ℝ)/(↑(t*q : ℕ):ℝ)))) ∧
    (∃ᶠ k in atTop, (∑ i ∈ I.filter (fun i => w i = W), c i k * α^(m i k)) ≠ 0 ∧
       ‖((Y k - ∑ i ∈ I, c i k * α^(m i k) : E) : ℂ)‖ ≤
         C * ‖((α ^ (u k / (t*q)) : E) : ℂ)‖^(W+1))

theorem raw_fits (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (ha : α ≠ 0) {Y : ℕ → E} {D : ℕ} (h : Raw α u Y D) : Fits α u Y D := by
  obtain ⟨q,t,W,I,w,m,c,C,hq,ht,hn,hgap,hc,hfreq⟩ := h
  let X := fun k => α ^ (u k / (t*q))
  let v := fun i k => c i k * α ^ (m i k) / (X k)^w i
  refine ⟨q,t,W,I,w,v,C,hq,ht,hn,hgap,fun i hi =>
    fitted_shift hu hp ha (Nat.mul_pos ht hq) (m i) (c i) (hc i hi).1 (hc i hi).2, ?_⟩
  refine hfreq.mono fun k hk => ?_
  have he (i) : X k ^ w i * v i k = c i k * α^(m i k) :=
    mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ ha))
  constructor
  · intro hz
    apply hk.1
    rw [← mul_zero (X k ^ W), ← hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [← (Finset.mem_filter.mp hi).2, he]
  · change ‖((Y k - ∑ i ∈ I, X k ^ w i * v i k : E) : ℂ)‖ ≤ _
    simp_rw [he]
    exact hk.2

theorem raw_escape (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (Y : ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ))
    (h : ∀ D : ℕ, 0 < D → Raw α u Y D) : False :=
  certificate_escape hu hp ha ha1 Y hy fun D hD => raw_fits hu hp ha (h D hD)

end
end Star
