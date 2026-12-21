module
public import Star.Escape
/-!
Finite certificates of a surviving cluster. The anchor indices u can be
any increasing subsequence. No ultrafilter appears in the hypotheses.
-/
@[expose] public section
open Seam Filter Topology Kepler.Moving Height
namespace Star
noncomputable section

variable {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ} {α : E}

def Fits (α : E) (u : ℕ → ℕ) (Y : ℕ → E) (D : ℕ) : Prop :=
  ∃ (q t W : ℕ) (I : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℕ)
    (c : ℕ × ℕ → ℕ → E) (C : ℝ),
    0 < q ∧ 0 < t ∧ ¬ t ∣ W ∧
    (∀ i ∈ I, ¬ t ∣ w i → t*(D^2*q) < w i) ∧
    (∀ i ∈ I, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, logHeight₁ (c i k) ≤ ε * u k) ∧
    (∃ᶠ k in atTop, (∑ i ∈ I.filter (fun i => w i = W), c i k) ≠ 0 ∧
       ‖((Y k - ∑ i ∈ I, (α ^ (u k / (t*q))) ^ w i * c i k : E) : ℂ)‖ ≤
         C * ‖((α ^ (u k / (t*q)) : E) : ℂ)‖^(W+1))

/-- General finite certificate obstruction, including cross-frequencies and
phase-dependent windows. The coefficient is summed over the entire fibre. -/
theorem certificate_escape (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (Y : ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ))
    (hfit : ∀ D : ℕ, 0 < D → Fits α u Y D) : False := by
  classical
  apply escape ha ha1 Y hy
  intro D hD
  obtain ⟨q,t,W,I,w,c,C,hq,ht,hn,hgap,hc,hfreq⟩ := hfit D hD
  let fiber := I.filter (fun i => w i = W)
  let X := fun k => α ^ (u k / (t*q))
  let y := fun k => Y k - ∑ i ∈ I, X k ^ w i * c i k
  let l := (atTop : Filter ℕ) ⊓ 𝓟 {k | (∑ i ∈ fiber, c i k) ≠ 0 ∧
      ‖(y k:ℂ)‖ ≤ C * ‖(X k:ℂ)‖^(W+1)}
  have : l.NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of l
  have hle : (U : Filter ℕ) ≤ l := Ultrafilter.of_le _
  let g : Frame U u := ⟨hle.trans inf_le_left,hu,hp⟩
  have hev : ∀ᶠ k in (U : Filter ℕ), (∑ i ∈ fiber, c i k) ≠ 0 ∧
      ‖(y k:ℂ)‖ ≤ C * ‖(X k:ℂ)‖^(W+1) :=
    (show ∀ᶠ k in l, (∑ i ∈ fiber, c i k) ≠ 0 ∧
        ‖(y k:ℂ)‖ ≤ C * ‖(X k:ℂ)‖^(W+1) from
      eventually_inf_principal.mpr (Eventually.of_forall fun _ hx => hx)).filter_mono hle
  let A := fun i => if i ∈ I then Seam.mk U (c i) else 0
  have hA (i) : A i ∈ R g E := by
    unfold A
    split
    · rename_i hi
      exact (mem_R g).mpr (fun ε he => (hc i hi ε he).filter_mono g.up)
    · exact (R g E).zero_mem
  have hne : ∑ i ∈ fiber, A i ≠ 0 := by
    have he : ∑ i ∈ fiber, A i = Seam.mk U (∑ i ∈ fiber, c i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_filter.mp hi).1
    rw [he]
    intro hz
    obtain ⟨k,hk,he'⟩ := (hev.and (mk_eq.mp (hz.trans (map_zero (Seam.mk U)).symm))).exists
    exact hk.1 (by simpa only [Finset.sum_apply,Pi.zero_apply] using he')
  have hrem : Scaled (S g E) (Seam.mk U X) (W+1)
      (Seam.mk U Y - ∑ i ∈ I, (Seam.mk U X)^w i * A i) := by
    let v := fun k => y k / (X k)^(W+1)
    refine ⟨Seam.mk U v, (mem_S g).mpr (slow_const g C ?_), ?_⟩
    · filter_upwards [hev] with k hk
      simp only [v,Subfield.coe_div,val_pow,norm_div,norm_pow]
      exact (div_le_iff₀ (pow_pos (norm_pos_alpha (pow_ne_zero _ ha)) _)).mpr hk.2
    · have hsm : (∑ i ∈ I, (Seam.mk U X)^w i * A i) =
          Seam.mk U (∑ i ∈ I, X^w i * c i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [map_mul,map_pow]; simp only [A,ite_eq_left hi]
      rw [hsm,← map_sub, ← map_pow, ← map_mul]
      apply congrArg (Seam.mk U)
      funext k
      simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Finset.sum_apply]
      exact (mul_div_cancel₀ (y k) (pow_ne_zero (W+1) (pow_ne_zero _ ha))).symm
  have hr := R_le_S (E := E) g
  obtain ⟨w',hnd,hw',hf⟩ := isolate _ _ hr (fun _ h _ => hr (inv_R g h))
    (scale_S g ha1 (t*q)) I w A hA ht hgap hn hne hrem
  exact ⟨U,g,q,t,w',hq,ht,hnd,hw',hf⟩

/-- Even if the approximants are quotients of several different prefixes,
it suffices to construct one normalized residual under algebraicity. -/
theorem transcendence_of_certificates (z : ℂ) (a : ℂ) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (h : IsAlgebraic ℚ z → ∃ (F : Subfield ℂ) (_ : NumberField F) (x : F) (Y : ℕ → F),
      (x:ℂ) = a ∧ (∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ)) ∧
      ∀ D : ℕ, 0 < D → Fits x u Y D) : Transcendental ℚ z := by
  intro hz
  obtain ⟨F,hF,x,Y,rfl,hY,hfit⟩ := h hz
  exact certificate_escape hu hp (fun hx => ha0 (congrArg F.subtype hx)) ha1 Y hY hfit

end
end Star
