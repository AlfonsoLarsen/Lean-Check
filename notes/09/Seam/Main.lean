module

public import Seam.Core
public import Seam.Fixed
public import Seam.ControlsSign
public import Seam.ControlsBinary

/-! The single-variable theorem and the control specializations. -/
@[expose] public section
open Filter Topology
namespace Seam

theorem seam_rational_function
    (P Q : Polynomial ℂ)
    (hPalg : ∀ n, IsAlgebraic ℚ (P.coeff n))
    (hQalg : ∀ n, IsAlgebraic ℚ (Q.coeff n))
    (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 1) (hPne : P ≠ 0)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hα1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hpol : ∀ k, Q.eval (α ^ u k) ≠ 0) :
    Transcendental ℚ (∑' k, P.eval (α ^ u k) / Q.eval (α ^ u k)) :=
  fixed_of_core core_proof P Q hPalg hQalg hP0 hQ0 hPne α hα hα0 hα1
    u hmono hu r hr hn hlim hpol

/-- The denominator sign in binary Binet formulas can vary with k.
This is a direct specialization of the same window proof. -/
theorem binary_signs : SignStatement := controls_sign_of_core core_proof

theorem lambert_noninteger_ratio
    (B : ℕ) (hB : 2 ≤ B) (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((B : ℝ) ^ u k - 1)) :=
  controls_lambert_minus seam_rational_function B hB u hmono hu r hr hn hlim

theorem lambert_plus_noninteger_ratio
    (B : ℕ) (hB : 2 ≤ B) (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((B : ℝ) ^ u k + 1)) :=
  controls_lambert_plus seam_rational_function B hB u hmono hu r hr hn hlim

theorem fibonacci_noninteger_ratio
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (Nat.fib (u k) : ℝ)) :=
  controls_fibonacci binary_signs u hmono hu r hr hn hlim

theorem pell_noninteger_ratio
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (pell (u k) : ℝ)) :=
  controls_pell binary_signs u hmono hu r hr hn hlim

theorem lucas_noninteger_ratio
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (lucas (u k) : ℝ)) :=
  controls_lucas binary_signs u hmono hu r hr hn hlim

open Polynomial in
/-- Direct analytic convergence, independently of transcendence. -/
theorem seam_summable
    (P Q : Polynomial ℂ)
    (hPalg : ∀ n, IsAlgebraic ℚ (P.coeff n))
    (hQalg : ∀ n, IsAlgebraic ℚ (Q.coeff n))
    (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 1)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hα1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hmono : StrictMono u) :
    Summable (fun k => P.eval (α ^ u k) / Q.eval (α ^ u k)) := by
  have hzero : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  obtain ⟨E, _, hα, _, ⟨p, hpP⟩, ⟨q, hqQ⟩⟩ := fixed_data_field P Q hPalg hQalg α 0 hα hzero
  let x : E := ⟨α, hα⟩
  have hx : x ≠ 0 := fun e => hα0 (congrArg E.subtype e)
  have hpz : p.eval 0 = 0 := by
    apply E.subtype.injective
    rw [map_zero, ← eval_zero_map, hpP, hP0]
  have hqz : q.eval 0 = 1 := by
    apply E.subtype.injective
    rw [map_one, ← eval_zero_map, hqQ, hQ0]

  have h := series_summable hpz hqz hx hα1 hmono
  refine h.congr (fun i => ?_)
  change E.subtype (p.eval (x ^ u i) / q.eval (x ^ u i)) = _
  rw [map_div₀, ← eval_map_apply, ← eval_map_apply, hpP, hqQ, map_pow]
  rfl

end Seam
