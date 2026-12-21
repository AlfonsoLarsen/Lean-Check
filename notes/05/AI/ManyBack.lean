module
public import AI.Back
public import AI.FreeSet

/-!
# Re-anchoring a family of residual equations

Backward translation of the ultrafilter and forward translation of a
representative induce an isomorphism on the fields of small coefficients.
Consequently a free set stays free after the change of frame, even with
coefficients from the entire new field. The same translation amplifies
each residual polynomial equation to any prescribed order.
-/

@[expose] public section
namespace SeamAI
open Seam Filter Topology MvPolynomial Kepler.Moving Height

noncomputable section
variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ} {r : ℝ} {ι : Type}

lemma transport_slow (g : Frame U u) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r))
    (J : ℕ) (y : H U E) (hy : y ∈ S g E) :
    transport g J E y ∈ S (back_frame g J) E := by
  obtain ⟨f,rfl⟩ := rep y
  rw [transport_mk,mem_S]
  rw [mem_S] at hy
  have hr' : 0 < r := zero_lt_one.trans hr
  let B := r^J+1
  have hB : 0 < B := by unfold B; positivity
  have hlim := (ratio_steps g.pos hl J).eventually (ge_mem_nhds (lt_add_one _))
  intro ε he
  filter_upwards [(forward_tendsto g J).eventually (hy (ε / B) (div_pos he hB)),
    hlim.filter_mono (back_frame g J).up] with k hk hk'
  apply hk.trans
  apply Real.exp_le_exp.mpr
  have hku : (u (k+J):ℝ) ≤ B * (u k:ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr (g.pos k))).mp hk'
  apply (mul_le_mul_of_nonneg_left hku (div_pos he hB).le).trans_eq
  rw [← mul_assoc,div_mul_cancel₀ _ hB.ne']

variable [NumberField E]

lemma transportK_surjective (g : Frame U u) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r))
    (J : ℕ) : Function.Surjective (transportK g hr hl J E) := by
  rintro ⟨y,hy⟩
  change y ∈ R (back_frame g J) E at hy
  obtain ⟨f,rfl⟩ := rep y
  rw [mem_R] at hy
  have hsmall : Seam.mk U (fun k => f (k-J)) ∈ R g E := by
    rw [mem_R]
    intro ε he
    have h := hy ε he
    rw [backU,Ultrafilter.coe_map,Filter.eventually_map] at h
    filter_upwards [h] with k hk
    exact hk.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (g.mono.monotone (Nat.sub_le k J))) he.le)
  refine ⟨⟨_,hsmall⟩,Subtype.ext ?_⟩
  change transport g J E (Seam.mk U (fun k => f (k-J))) = Seam.mk _ f
  simp only [transport_mk, Nat.add_sub_cancel]

def backEquiv (g : Frame U u) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r)) (J : ℕ) :
    subK g E ≃+* subK (back_frame g J) E :=
  RingEquiv.ofBijective (transportK g hr hl J E)
    ⟨(transportK g hr hl J E).injective,transportK_surjective g hr hl J⟩

lemma back_aeval (g : Frame U u) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r)) (J : ℕ)
    (z : ι → ℕ → E) (p : MvPolynomial ι (subK g E)) :
    aeval (fun i => Seam.mk (backU U J) (fun k => z i (k+J)))
        (p.map (backEquiv g hr hl J).toRingHom) =
      transport g J E (aeval (fun i => Seam.mk U (z i)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [map_C,aeval_C,aeval_C]; rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp => rw [map_mul,map_mul,hp,map_X,aeval_X,map_mul,aeval_X,map_mul,transport_mk]

theorem back_many_scaled (g : Frame U u) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r))
    {α : E} (ha : α ≠ 0) (W : ℕ) (z : ι → ℕ → E) (p : MvPolynomial ι (subK g E))
    (hy : ¬ (aeval (fun i => Seam.mk U (z i)) p ≠ 0 ∧
      (aeval (fun i => Seam.mk U (z i)) p)⁻¹ ∈ S g E)) :
    ∀ᶠ J in atTop, Scaled (S (back_frame g J) E) (scale (backU U J) α u 1) W
      (aeval (fun i => Seam.mk (backU U J) (fun k => z i (k+J)))
        (p.map (backEquiv g hr hl J).toRingHom)) := by
  filter_upwards [transport_scaled g hr hl ha W _ hy] with J hJ
  rwa [back_aeval]

theorem back_freeSet (g : Frame U u) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r)) (J : ℕ)
    (z : ι → ℕ → E) (hz : FreeSet (subK g E) (S g E) (fun i => Seam.mk U (z i))) :
    FreeSet (subK (back_frame g J) E) (S (back_frame g J) E)
      (fun i => Seam.mk (backU U J) (fun k => z i (k+J))) := by
  intro p hp
  let e := backEquiv (E := E) g hr hl J
  obtain ⟨q,rfl⟩ := MvPolynomial.map_surjective e.toRingHom e.surjective p
  have hq : q ≠ 0 := fun h => hp (by rw [h,map_zero])
  obtain ⟨hn,hi⟩ := hz q hq
  unfold e
  rw [back_aeval,← map_inv₀]
  exact ⟨(map_ne_zero_iff _ (transport g J E).injective).mpr hn, transport_slow g hr hl J _ hi⟩

end
end SeamAI
