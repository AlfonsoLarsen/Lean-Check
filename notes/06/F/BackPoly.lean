module

public import F.Window

/-!
Backward displacement as an exact polynomial in the scale.
The constant term vanishes, so the same displacement transports
the initial coefficients without changing the residual coordinates.
-/

@[expose] public section
open Filter Topology Height Seam SeamAI
namespace Fred
noncomputable section

variable {E : Subfield ℂ} [NumberField E] {α : E} {d : ℕ} {c : ℕ → E}
    {u n : ℕ → ℕ} {U : Ultrafilter ℕ}

theorem Z_back_poly (g : Frame U u) (ha : α ≠ 0) (hd : 2 ≤ d)
    (hc : Tendsto (fun j => logHeight₁ (c j) / (d:ℝ)^j) atTop (𝓝 0))
    (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun k => (d:ℝ)^(n k) / (u k:ℝ)) atTop (𝓝 1))
    (t m : ℕ) (hm : 0 < m) (ht : d^t ∣ m) :
    ∃ p : Polynomial (subK g E),
      Z U α d c n - Z U α d c (fun k => n k - t) =
        scale U α u m * p.eval₂ (subK g E).subtype (scale U α u m) := by
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [Nat.sub_zero, sub_self, Polynomial.eval₂_zero, mul_zero]
  | succ t ih =>
    obtain ⟨p,hp⟩ := ih ((pow_dvd_pow d (Nat.le_succ t)).trans ht)
    obtain ⟨a,ha',he⟩ := Z_back_step g ha hd hc hn hs (t+1) m hm ht
    have hZ : Z U α d c (fun k => n k - (t+1) + 1) = Z U α d c (fun k => n k - t) := by
      apply mk_eq.mpr
      filter_upwards [(hn.eventually (eventually_ge_atTop (t+1))).filter_mono g.up] with k hk
      exact congrArg (pref α d c) (by omega)
    rw [hZ] at he
    let e := m / d^(t+1)
    have hpos : 0 < e := Nat.div_pos (Nat.le_of_dvd hm ht) (pow_pos (by omega) _)
    refine ⟨p + Polynomial.monomial (e - 1) ⟨a,ha'⟩, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_monomial, mul_add, ← hp]
    have hex : m / d^(t+1) = e - 1 + 1 := (Nat.sub_add_cancel hpos).symm
    rw [hex, pow_succ] at he
    change _ = _ + scale U α u m * (a * scale U α u m ^ (e-1))
    rw [mul_comm a, ← mul_assoc, mul_comm (scale U α u m) (_ ^ _), ← he]
    ring

end
end Fred
