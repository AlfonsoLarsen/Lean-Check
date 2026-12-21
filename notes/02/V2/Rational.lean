module

public import V2.Main

/-! # Razón límite expresada como un racional -/

@[expose] public section

open Filter Topology
namespace Kepler.Moving

/-- La suma de recíprocos de Fibonacci es trascendente si la razón límite
de los índices es racional, mayor que uno y no entera. -/
theorem fibonacci_noninteger_ratio (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (Nat.fib (u k) : ℝ)) := by
  have hd := r.den_pos
  have hb : 2 ≤ r.den := by
    by_contra h
    have he : r.den = 1 := by omega
    exact hn ⟨r.num, by simpa [he] using r.num_div_den⟩
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr (zero_le_one.trans hr.le)
  have hq : (r.num.natAbs : ℚ) / r.den = r := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hnum, Rat.num_div_den]
  have hab : r.den < r.num.natAbs := by
    rw [← hq, one_lt_div (Nat.cast_pos.mpr hd)] at hr
    exact_mod_cast hr
  have heq : (r.num.natAbs : ℝ) / r.den = (r : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) hq
  apply fibonacci_rational_limit u hmono hu r.num.natAbs r.den hab hb r.reduced
  rwa [heq]

end Kepler.Moving
