module
public import F.Project
public import F.Bridge
public import F.PickSplit
public import F.Split
public import F.Jump
public import F.JumpVar
public import F.Move
public import F.Degree
public import F.SyncWindow

/-! Algebraic independence for arbitrary nonzero Fredholm coefficients
in a fixed number field, with logarithmic height little-o of the power.
The direct proof of independence does not rely on the quantitative theorem. -/

@[expose] public section
namespace Fred
open Filter Topology Height Seam SeamAI Kepler.Moving MvPolynomial
variable {ι : Type} {E : Subfield ℂ} [NumberField E] {α : E}
    {d : ι → ℕ} {c : ι → ℕ → E}

theorem pick [Fintype ι] (hd : ∀ i, 2 ≤ d i) (hi : Function.Injective d) :
    Pick d :=
  pick_of_split d hd hi (fun b hb => splitting b hb d hd)

section Finite
variable [Fintype ι]

theorem finite_independence (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hd : ∀ i, 2 ≤ d i) (hi : Function.Injective d)
    (hc0 : ∀ i j, c i j ≠ 0)
    (hc : ∀ i, Tendsto (fun k => logHeight₁ (c i k) / (d i:ℝ)^k) atTop (𝓝 0)) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => value α (d i) (c i)) := by
  classical
  rw [← Algebra.IsAlgebraic.algebraicIndependent_iff ℚ _, algebraicIndependent_iff]
  intro P hv
  by_contra hP
  obtain ⟨u,n,hu,hu0,hn,hs⟩ := sync d hd
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let g : Frame U u := ⟨Ultrafilter.of_le atTop,hu,hu0⟩
  let := signs_charZero U E
  obtain ⟨R,hB,hR,hz⟩ := project g ha ha1 hd hc hn hs
  let w := fun j i => Z U α (d i) (c i) (fun k => n i k + j)
  have hx := scale_S g ha1 1
  have hstep (i : ι) (j : ℕ) : ∃ a ∈ R, a ≠ 0 ∧
      w (j+1) i - w j i = (scale U α u 1)^(d i ^ j) * a := by
    obtain ⟨a,hm,ha0,he⟩ := Z_fwd_step g ha (hd i) (hc i) (hn i) (hs i) (hc0 i) j
    exact ⟨a,hB hm,ha0,he⟩
  obtain ⟨G,a,hG,hA,h⟩ := jump R _ _ hR hx _ hz
    (fun i => Z_mem g ha ha1 (hd i) (hc i) (hn i)) P hP w rfl d
    hstep (final_scaled g ha ha1 hd hc hn hs P hv)
  exact bridge R _ _ hR hx (scale_ne ha _)
    (scale_tiny g ha ha1 (by decide : 0 < 1)) G d hd a hA h (pick hd hi) hG

theorem fredholm_measure (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hd : ∀ i, 2 ≤ d i) (hi : Function.Injective d)
    (hc0 : ∀ i j, c i j ≠ 0)
    (hc : ∀ i, Tendsto (fun k => logHeight₁ (c i k) / (d i:ℝ)^k) atTop (𝓝 0))
    (s : Finset (ι →₀ ℕ)) : measure E s (fun i => value α (d i) (c i)) := by
  classical
  by_contra bad
  obtain ⟨A,hA,hf⟩ := failure ha ha1 s _ bad
  obtain ⟨u,n,v,hu,hu0,hn,hs,hv,hlo,hhi⟩ := sync_window d hd A hA
  obtain ⟨a,han,has,hav⟩ := hf u v hv hlo hhi
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let g : Frame U u := ⟨Ultrafilter.of_le atTop,hu,hu0⟩
  let := signs_charZero U E
  obtain ⟨P,hP,hsmall⟩ := move g ha ha1 hd hc hn hs s a han has hav
  obtain ⟨R,hB,hR,hz⟩ := project g ha ha1 hd hc hn hs
  let w := fun j i => Z U α (d i) (c i) (fun k => n i k + j)
  have hx := scale_S g ha1 1
  have hstep (i : ι) (j : ℕ) : ∃ a ∈ R, a ≠ 0 ∧
      w (j+1) i - w j i = (scale U α u 1)^(d i ^ j) * a := by
    obtain ⟨b,hm,ha0,he⟩ := Z_fwd_step g ha (hd i) (hc i) (hn i) (hs i) (hc0 i) j
    exact ⟨b,hB hm,ha0,he⟩
  obtain ⟨G,b,hG,hb,h⟩ := jumpVar R _ _ hR hx _ hz
    (fun i => Z_mem g ha ha1 (hd i) (hc i) (hn i)) P hP hB w rfl d hstep hsmall
  exact bridge R _ _ hR hx (scale_ne ha _)
    (scale_tiny g ha ha1 (by decide : 0 < 1)) G d hd b hb h (pick hd hi) hG

theorem fredholm_fixed_degree (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hd : ∀ i, 2 ≤ d i) (hi : Function.Injective d)
    (hc0 : ∀ i j, c i j ≠ 0)
    (hc : ∀ i, Tendsto (fun k => logHeight₁ (c i k) / (d i:ℝ)^k) atTop (𝓝 0))
    (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : MvPolynomial ι ℤ, P ≠ 0 → P.totalDegree ≤ D →
      Real.exp (-(C * (1 + Real.log (1 + (↑(P.support.sup fun m => (P.coeff m).natAbs) : ℝ))))) ≤
        ‖MvPolynomial.aeval (fun i => value α (d i) (c i)) P‖ :=
  fixed_degree E _ (fredholm_measure ha ha1 hd hi hc0 hc) D

end Finite

/-- The simultaneous assertion, including all integer bases d ≥ 2. -/
theorem fredholm_independent (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hd : ∀ i, 2 ≤ d i) (hi : Function.Injective d)
    (hc0 : ∀ i j, c i j ≠ 0)
    (hc : ∀ i, Tendsto (fun k => logHeight₁ (c i k) / (d i:ℝ)^k) atTop (𝓝 0)) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => ∑' j, (c i j : ℂ) * (α : ℂ) ^ ((d i) ^ j)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  have h := finite_independence (d := d ∘ (Subtype.val : t → ι)) (c := c ∘ Subtype.val)
    ha ha1 (fun i => hd _) (hi.comp Subtype.val_injective) (fun i => hc0 _) (fun i => hc _)
  simpa only [value, Function.comp_apply,Subfield.coe_mul,val_pow] using h

theorem nishioka (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (σ : {d : ℕ // 2 ≤ d} → ℕ → E) (hnz : ∀ d h, σ d h ≠ 0)
    (hsmall : ∀ d, Tendsto (fun h => logHeight₁ (σ d h) / (d.val : ℝ)^h) atTop (𝓝 0)) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun d : {d : ℕ // 2 ≤ d} => ∑' h, (σ d h : ℂ) * (α : ℂ) ^ (d.val ^ h)) :=
  fredholm_independent ha ha1 (fun d => d.property) Subtype.val_injective hnz hsmall

#print axioms nishioka
#print axioms fredholm_independent
#print axioms fredholm_measure
#print axioms fredholm_fixed_degree
end Fred
