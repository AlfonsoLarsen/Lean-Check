module

public import AI.ManyOrbit
public import AI.Limit
public import AI.MomentTails

/-! A polynomial relation among finitely many limiting moments gives a
single estimate on their moving prefixes, at every strictly lower order. -/

@[expose] public section
open Seam Filter Topology Kepler.Moving MvPolynomial
namespace SeamAI

variable {E : Subfield ℂ} [NumberField E] {U : Ultrafilter ℕ}
  {u : ℕ → ℕ} {α : E} {r : ℝ}

theorem many_scaled (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    {ι : Type} [Fintype ι] (s : ι → ℕ) {J d w : ℕ} (hd : 0 < d) (hw : (w : ℝ)/d < r^J)
    [CharZero (H U E)] (P : MvPolynomial ι ℚ)
    (hF : aeval (fun i => moment (α : ℂ) u (s i)) P = 0) :
    Scaled (S g E) (scale U α u d) w (aeval (manyZ U α u s J) P) := by
  choose C _ hC using fun i => momPref_tail_shift ha ha1 g.mono g.pos hl hd hw (s i)
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  apply signs_scaled_limit g ha ha1 hd (C := B)
    (z := fun i k => momPref α u (s i) (k+J)) _ P hF
  intro i
  filter_upwards [hC i] with k hk
  exact hk.trans (mul_le_mul_of_nonneg_right (hB (Set.mem_range_self i)) (by positivity))

end SeamAI
