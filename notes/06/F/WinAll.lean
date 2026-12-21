module

public import F.BackPoly

/-!
A fixed loss in the prefix-height bound can be made arbitrarily small.
For every L > 0 use L backward steps on each sequence and a common
denominator divisible by every dᵢ^L. In particular the lost height is
at most C u/L for C independent of L.
-/

@[expose] public section

open Filter Topology Height Seam SeamAI
namespace Fred

theorem all_windows {ι : Type} [Fintype ι] {E : Subfield ℂ} [NumberField E]
    {α : E} {U : Ultrafilter ℕ} {u : ℕ → ℕ} (g : Frame U u) (ha : α ≠ 0)
    {d : Option ι → ℕ} {n : Option ι → ℕ → ℕ} {c : Option ι → ℕ → E}
    (hd : ∀ i, 2 ≤ d i)
    (hc : ∀ i, Tendsto (fun k => logHeight₁ (c i k) / (d i:ℝ)^k) atTop (𝓝 0))
    (hn : ∀ i, Tendsto (n i) atTop atTop)
    (hs : ∀ i, Tendsto (fun k => (d i:ℝ)^(n i k) / (u k:ℝ)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ∃ (q : ℕ) (Y : ℕ → E) (V : ι → ℕ → E), 0 < q ∧
      (∀ᶠ k in (U:Filter ℕ), logHeight₁ (Y k) + ∑ i, logHeight₁ (V i k) ≤ C * u k / L) ∧
      (∃ p : Polynomial (subK g E), Z U α (d none) (c none) (n none) - Seam.mk U Y =
        scale U α u (L*q) * p.eval₂ (subK g E).subtype (scale U α u (L*q))) ∧
      ∀ i, ∃ p : Polynomial (subK g E),
        Z U α (d (some i)) (c (some i)) (n (some i)) - Seam.mk U (V i) =
          scale U α u (L*q) * p.eval₂ (subK g E).subtype (scale U α u (L*q)) := by
  classical
  choose C hC hB using fun i => window_budget α (hd i) (hc i) (hn i) (hs i)
  refine ⟨∑ i, C i, Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
  let q := ∏ i, (d i)^L
  have hq : 0 < q := Finset.prod_pos fun i _ => pow_pos (by have := hd i; omega) L
  have hdv (i) : (d i)^L ∣ L*q :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (d j)^L) (Finset.mem_univ i)) L
  let Y := fun i k => pref α (d i) (c i) (n i k - L)
  have hp (i) := Z_back_poly g ha (hd i) (hc i) (hn i) (hs i) L (L*q) (Nat.mul_pos hL hq) (hdv i)
  refine ⟨q, Y none, fun i => Y (some i), hq, ?_, hp none, fun i => hp (some i)⟩
  have hh := eventually_all.mpr fun i => (hB i L).filter_mono g.up
  filter_upwards [hh] with k hk
  have hsum : (∑ i, logHeight₁ (Y i k)) ≤ (∑ i, C i) * u k / L := by
    rw [Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hdl : L ≤ (d i)^L :=
      Nat.le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (hd i) L))
    refine (hk i).trans (div_le_div_of_nonneg_left
      (mul_nonneg (hC i).le (Nat.cast_nonneg _)) (Nat.cast_pos.mpr hL) ?_)
    exact_mod_cast hdl
  rw [Fintype.sum_option] at hsum
  exact hsum

end Fred
