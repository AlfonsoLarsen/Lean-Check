module
public import PolySeam.EffectiveCalendar

@[expose] public section

/-! # Finite rational data determining the two calendar coefficients -/

namespace PolySeam

structure PhaseInput (ι : Type) where
  b : ℕ
  d : ι → ℕ
  c : ι → ℚ

namespace PhaseInput

variable {ι : Type} (a : PhaseInput ι)

structure Valid : Prop where
  hb : 1 < a.b
  hd : ∀ i, 0 < a.d i
  hc : ∀ i, 0 < a.c i

noncomputable def w (x : ι × ℤ) : ℝ := lead a.b (a.d x.1) (a.c x.1) x.2

noncomputable def m (x : ι × ℤ) : ℝ := second a.b (a.d x.1) (a.c x.1) x.2

end PhaseInput

end PolySeam
