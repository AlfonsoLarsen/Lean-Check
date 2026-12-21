module
public import AI.Small

/-! Backwards re-anchoring multiplies any fixed positive exponential margin
by an arbitrarily large constant. No compatibility of different ultrafilters
is assumed. Both polynomial witnesses use the same re-anchoring. -/

@[expose] public section
namespace SeamAI
open Seam Filter Topology Polynomial Kepler.Moving Height

noncomputable section
variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ} {r : ℝ}

def backU (U : Ultrafilter ℕ) (J : ℕ) := Ultrafilter.map (fun h => h-J) U

lemma back_frame (g : Frame U u) (J : ℕ) : Frame (backU U J) u := by
  refine ⟨?_,g.mono,g.pos⟩
  rw [backU, Ultrafilter.coe_map]
  exact (tendsto_sub_atTop_nat J).mono_left g.up

lemma forward_tendsto (g : Frame U u) (J : ℕ) :
    Tendsto (fun k => k+J) (backU U J : Filter ℕ) (U : Filter ℕ) := by
  rw [backU, Ultrafilter.coe_map]
  apply tendsto_map'
  refine tendsto_id.congr' ?_
  filter_upwards [(eventually_ge_atTop J).filter_mono g.up] with k hk
  exact (Nat.sub_add_cancel hk).symm

def transport (g : Frame U u) (J : ℕ) (E : Subfield ℂ) :
    H U E →+* H (backU U J) E where
  toFun y := y.compTendsto (fun k => k+J) (forward_tendsto g J)
  map_one' := rfl
  map_zero' := rfl
  map_mul' x y := by
    obtain ⟨f,rfl⟩ := rep x
    obtain ⟨v,rfl⟩ := rep y
    rfl
  map_add' x y := by
    obtain ⟨f,rfl⟩ := rep x
    obtain ⟨v,rfl⟩ := rep y
    rfl

lemma transport_mk (g : Frame U u) (J : ℕ) (f : ℕ → E) :
    transport g J E (Seam.mk U f) = Seam.mk (backU U J) (fun k => f (k+J)) := rfl

private lemma margin (g : Frame U u) (f : ℕ → E)
    (hy : ¬ (Seam.mk U f ≠ 0 ∧ (Seam.mk U f)⁻¹ ∈ S g E)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in (U : Filter ℕ), ‖(f k : ℂ)‖ ≤ Real.exp (-(ε * u k)) := by
  by_cases h : Seam.mk U f = 0
  · refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [mk_eq.mp (show Seam.mk U f = Seam.mk U (fun _ => (0:E)) from h)] with k hk
    rw [hk,Subfield.coe_zero,norm_zero]
    exact (Real.exp_pos _).le
  have h' : ¬ slow U u (fun i => (f i)⁻¹) := fun hs => hy ⟨h,(mem_S g).mpr hs⟩
  unfold slow at h'
  obtain ⟨ε,hε⟩ := not_forall.mp h'
  obtain ⟨he,hnot⟩ := not_imp.mp hε
  refine ⟨ε,he,?_⟩
  filter_upwards [Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hnot)] with k hk
  rw [Subfield.coe_inv,norm_inv,not_le] at hk
  rw [Real.exp_neg]
  by_cases hz : ‖(f k:ℂ)‖ = 0
  · rw [hz]; exact (inv_pos.mpr (Real.exp_pos _)).le
  exact ((lt_inv_comm₀ (Real.exp_pos _) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hk).le

lemma transport_scaled (g : Frame U u)
    (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r))
    {α : E} (ha : α ≠ 0) (W : ℕ) (y : H U E)
    (hy : ¬ (y ≠ 0 ∧ y⁻¹ ∈ S g E)) :
    ∀ᶠ J in atTop, Scaled (S (back_frame g J) E) (scale (backU U J) α u 1) W
      (transport g J E y) := by
  obtain ⟨f,rfl⟩ := rep y
  obtain ⟨ε,he,hb⟩ := margin g f hy
  let c := -((W:ℝ)*Real.log ‖(α:ℂ)‖)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_gt_atTop (c / ε))] with J hJ
  let x (k : ℕ) := α ^ (u k / 1)
  let v (k : ℕ) := f (k+J) / x k ^ W
  refine ⟨Seam.mk (backU U J) v, (mem_S _).mpr (slow_const (back_frame g J) 1 ?_), ?_⟩
  · have hv := (ratio_steps g.pos hl J).eventually (le_mem_nhds hJ)
    filter_upwards [((forward_tendsto g J).eventually hb),
      hv.filter_mono (back_frame g J).up] with k hk hk'
    have hratio : c * (u k:ℝ) ≤ ε * (u (k+J):ℝ) := by
      have h1 := (div_le_iff₀' he).mp hk'
      rw [← mul_div_assoc] at h1
      exact (le_div_iff₀ (Nat.cast_pos.mpr (g.pos k))).mp h1
    simp only [v, x, Nat.div_one, Subfield.coe_div,val_pow,norm_div,norm_pow]
    apply div_le_one_of_le₀ _ (by positivity)
    apply hk.trans
    have hα := norm_pos_alpha ha
    conv_rhs => rw [← Real.exp_log hα, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    unfold c at hratio
    linarith
  · rw [transport_mk,scale, ← map_pow, ← map_mul]
    apply congrArg (Seam.mk _)
    funext k
    exact (mul_div_cancel₀ _ (pow_ne_zero W (pow_ne_zero (u k / 1) ha))).symm

variable [NumberField E]

lemma transport_small (g : Frame U u) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r))
    (J : ℕ) (y : H U E) (hy : y ∈ R g E) :
    transport g J E y ∈ R (back_frame g J) E := by
  obtain ⟨f,rfl⟩ := rep y
  rw [transport_mk,mem_R]
  rw [mem_R] at hy
  have hr' : 0 < r := zero_lt_one.trans hr
  let B := r^J+1
  have hB : 0 < B := by unfold B; positivity
  have hlim := (ratio_steps g.pos hl J).eventually (ge_mem_nhds (lt_add_one _))
  intro ε he
  filter_upwards [(forward_tendsto g J).eventually (hy (ε / B) (div_pos he hB)),
    hlim.filter_mono (back_frame g J).up] with k hk hk'
  apply hk.trans
  have hku : (u (k+J):ℝ) ≤ B * (u k:ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr (g.pos k))).mp hk'
  apply (mul_le_mul_of_nonneg_left hku (div_pos he hB).le).trans_eq
  rw [← mul_assoc,div_mul_cancel₀ _ hB.ne']

def transportK (g : Frame U u) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r)) (J : ℕ) (E : Subfield ℂ)
    [NumberField E] : subK g E →+* subK (back_frame g J) E :=
  ((transport g J E).comp (subK g E).subtype).codRestrict (subK (back_frame g J) E)
    fun y => transport_small (E := E) g hr hl J (y : H U E) y.property

private lemma transport_aeval (g : Frame U u) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r)) (J : ℕ)
    (Y : ℕ → E) (p : Polynomial (subK g E)) :
    aeval (Seam.mk (backU U J) (fun k => Y (k+J))) (p.map (transportK g hr hl J E)) =
      transport g J E (aeval (Seam.mk U Y) p) := by
  induction p using Polynomial.induction_on' with
  | add p t a b => rw [Polynomial.map_add, map_add, a,b,map_add,map_add]
  | monomial n a =>
    rw [map_monomial, aeval_monomial, aeval_monomial,map_mul,map_pow,transport_mk]
    rfl

/-- Pulling two nonunit polynomial values back to earlier frames preserves
the upper bounds on their degrees while making their joint order arbitrarily high. -/
theorem back_polynomials (g : Frame U u) (Y Z : ℕ → E) (p t : Polynomial (subK g E))
    (hp : p ≠ 0) (ht : t ≠ 0)
    (hy : ¬ (aeval (Seam.mk U Y) p ≠ 0 ∧ (aeval (Seam.mk U Y) p)⁻¹ ∈ S g E))
    (hz : ¬ (aeval (Seam.mk U Z) t ≠ 0 ∧ (aeval (Seam.mk U Z) t)⁻¹ ∈ S g E))
    {α : E} (ha : α ≠ 0) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r)) (W : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ (U' : Ultrafilter ℕ) (g' : Frame U' u)
        (p' t' : Polynomial (subK g' E)),
      p' ≠ 0 ∧ t' ≠ 0 ∧ p'.natDegree ≤ p.natDegree ∧ t'.natDegree ≤ t.natDegree ∧
      Scaled (S g' E) (scale U' α u 1) W (aeval (Seam.mk U' (fun k => Y (k+J))) p') ∧
      Scaled (S g' E) (scale U' α u 1) W (aeval (Seam.mk U' (fun k => Z (k+J))) t') := by
  apply eventually_atTop.mp
  filter_upwards [transport_scaled g hr hl ha W _ hy, transport_scaled g hr hl ha W _ hz]
    with J hJ hJ'
  refine ⟨backU U J, back_frame g J, p.map (transportK g hr hl J E),
    t.map (transportK g hr hl J E), Polynomial.map_ne_zero hp, Polynomial.map_ne_zero ht,
    natDegree_map_le, natDegree_map_le, ?_, ?_⟩
  · rwa [transport_aeval]
  · rwa [transport_aeval]

end
end SeamAI
