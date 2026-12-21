module
public import AI.MomentDefs
public import AI.Small

/-! Both moment coefficients have sublinear logarithmic height, also after any fixed shift. -/

@[expose] public section
open Filter Topology Seam
namespace SeamAI
noncomputable section

def momentCoeff (U : Ultrafilter ℕ) (E : Subfield ℂ) (u : ℕ → ℕ)
    (s t j : ℕ) (e : Fin 2) : H U E :=
  Seam.mk U (fun k => (u (k+j) : E) ^ (![s,t] e))

variable {U : Ultrafilter ℕ} {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ} {r : ℝ}

theorem momentCoeff_mem (g : Frame U u)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    (s t j : ℕ) (e : Fin 2) : momentCoeff U E u s t j e ∈ subK g E := by
  have h := (light_poly ((Polynomial.X : Polynomial E) ^ (![s,t] e)) g.mono).shifted hl g j
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
  exact h

omit [NumberField E] in
theorem momentCoeff_ne (g : Frame U u) (s t j : ℕ) (e : Fin 2) :
    momentCoeff U E u s t j e ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := (mk_eq.mp (show Seam.mk U (fun k => (u (k+j) : E) ^ (![s,t] e)) =
    Seam.mk U (fun _ => (0:E)) from hz)).exists
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (g.pos (k+j)).ne') hk

end
end SeamAI
