module

public import Kepler.Bridge
public import Kepler.Nonvanishing

/-!
# Comparison of the analytic upper bound and the arithmetic lower bound
-/

@[expose] public section

open Filter Topology
namespace Kepler.Fib

/-- Both estimates hold along the same subsequence, for the same nonzero value. -/
theorem transcendental_of_window (hwin : WindowProperty) : Transcendental ℚ fibSum := by
  intro halg
  obtain ⟨K,hK,hS,hw,ha⟩ := field_of_sum fibSum halg
  let _ : NumberField K := hK
  let s : K := ⟨fibSum,hS⟩
  let w : K := ⟨Real.sqrt 5,hw⟩
  let a : K := ⟨t,ha⟩
  obtain ⟨D,hD,hgap⟩ := norm_gap s w a rfl
  obtain ⟨L,hL⟩ := exists_weight_last_gt (D^2)
  have hlarge : 2 * (D^2 * 2^L) < weight L (L+1) := by
    rw [show 2 * (D^2 * 2^L) = D^2 * scale L by unfold scale; rw [pow_succ]; ring]
    exact hL
  obtain ⟨σ,hσ,f,hf⟩ := hwin K a rfl L
  let u (n : ℕ) := t ^ step L (σ n)
  let x (n : ℕ) := a ^ (2 * step L (σ n))
  let y (n : ℕ) := tailK s w (σ n)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one t_pos.le t_lt_one).comp
      ((step_tendsto L).comp hσ.tendsto_atTop)
  have hpos (n : ℕ) : 0 < u n := pow_pos t_pos _
  have hx (n : ℕ) : (x n : ℝ) = (u n)^2 := by
    change K.subtype (a ^ (2 * step L (σ n))) = (t ^ step L (σ n))^2
    rw [map_pow, mul_comm, pow_mul]
    rfl
  have hδ : Leads u (fun n => (y n : ℝ) - ((f.eval (x n) : K) : ℝ)) (weight L (L+1)) := by
    have hy (n : ℕ) : (y n : ℝ) = Y (σ n) := tailK_real s w rfl rfl _
    simp only [hy]
    exact hf
  obtain ⟨P,hsmall⟩ := nonvanishing hD (Nat.two_pow_pos L) hlarge
    (weight_last_odd L) f hu hpos x y hx hδ
  obtain ⟨n,hn,hlo⟩ := (hsmall.and (hσ.tendsto_atTop.eventually (hgap L P))).exists
  exact (not_lt.mpr hn.2) (hlo hn.1)

end Kepler.Fib
