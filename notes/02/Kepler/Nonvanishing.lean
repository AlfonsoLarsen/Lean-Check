module

public import Kepler.Jet
public import Kepler.Leading
public import Kepler.Orders
public import Kepler.Taylor

/-! # Nonvanishing and smallness after the first omitted term -/

@[expose] public section

namespace Kepler.Fib

open Filter Topology Polynomial

theorem tends_to_zero_of_leads {u δ : ℕ → ℝ} {w : ℕ}
    (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 < u n) (hw : 0 < w)
    (hδ : Leads u δ w) : Tendsto δ atTop (𝓝 0) := by
  obtain ⟨c, _, hc⟩ := hδ
  have hz := hc.mul (hu.pow w)
  rw [zero_pow hw.ne', mul_zero] at hz
  exact hz.congr (fun n => div_mul_cancel₀ _ (pow_ne_zero _ (hp n).ne'))

/-- The composed polynomial is either identically zero or has order at least N
in X. Its derivative in Y has order strictly less than N. After X = u²,
the odd order of the perturbation keeps the two contributions separated. -/
theorem nonvanishing {K : Subfield ℝ} {D B w : ℕ}
    (hD : 0 < D) (hB : 0 < B) (hw : 2 * (D ^ 2 * B) < w) (ho : Odd w)
    (f : Polynomial K) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 < u n)
    (x y : ℕ → K) (hx : ∀ n, (x n : ℝ) = (u n) ^ 2)
    (hδ : Leads u (fun n => (y n : ℝ) - ((f.eval (x n) : K) : ℝ)) w) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K, ∀ᶠ n in atTop,
      evalAux P (x n) (y n) ≠ 0 ∧ |(evalAux (K := ↥K) P (x n) (y n) : ℝ)| ≤ u n ^ (D ^ 2 * B) := by
  have hN : 0 < D ^ 2 * B := Nat.mul_pos (pow_pos hD _) hB
  obtain ⟨P, hP, r, hr, hdr⟩ := jet_exists hD hB f
  have hF : (∀ n, (((composed P f).eval (x n) : K) : ℝ) = 0) ∨
      ∃ m : ℕ, D ^ 2 * B ≤ m ∧
        Leads u (fun n => (((composed P f).eval (x n) : K) : ℝ)) (2 * m) := by
    by_cases hz : composed P f = 0
    · left
      intro n
      simp [hz]
    · obtain ⟨m, hm, _, hlead⟩ := poly_leads (composed P f) hz hu hp x hx
      exact Or.inr ⟨m, le_of_not_gt (fun h => hm (hP m h)), hlead⟩
  have hdy : composed (dy (D := D) (B := B) P) f ≠ 0 := by
    intro h
    apply hdr
    rw [h, coeff_zero]
  obtain ⟨j, _, hmin, hG⟩ := poly_leads _ hdy hu hp x hx
  have hj : j < D ^ 2 * B := (hmin r hdr).trans_lt hr
  obtain ⟨R, hcont, htaylor⟩ := taylor_aux (D := D) (B := B) P
  have hx0 : Tendsto (fun n => (x n : ℝ)) atTop (𝓝 0) := by
    simpa only [hx, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hu.pow 2
  have hf0 := poly_limit f hu x hx
  have hy0 : Tendsto (fun n => (y n : ℝ)) atTop (𝓝 ((f.coeff 0 : K) : ℝ)) := by
    have hδ0 := tends_to_zero_of_leads hu hp (Nat.zero_le _ |>.trans_lt hw) hδ
    simpa only [sub_add_cancel, zero_add] using hδ0.add hf0
  have hR : ∃ z : ℝ, Tendsto
      (fun n => R (x n : ℝ) (y n : ℝ) ((f.eval (x n) : K) : ℝ)) atTop (𝓝 z) :=
    ⟨_, (hcont.tendsto _).comp (hx0.prodMk_nhds (hy0.prodMk_nhds hf0))⟩
  have hgood := order_separation hp hu hN hw ho hj hF hG hδ hR
  refine ⟨P, ?_⟩
  filter_upwards [hgood] with n hn
  simp only [eval_composed] at hn
  rw [← htaylor (x n) (y n) (f.eval (x n))] at hn
  exact ⟨fun he => hn.1 (by simp [he]), hn.2⟩

end Kepler.Fib
