module

public import V2.Integral
public import V2.Bounds
public import V2.Tails

/-! Specialization of an auxiliary polynomial with integral coefficients. -/

@[expose] public section

open Filter Kepler.Fib
namespace Kepler.Moving
noncomputable section

/-- The normalized power at one index, seen as an element of the fixed field. -/
def spec {E : Subfield ℝ} {m D : ℕ} (v : Fin m → Fin (D + 1) → ℕ → E)
    (a : E) (u : ℕ → ℕ) (b L k : ℕ) (j : Fin (D + 1)) : E :=
  ∑ i, v i j k * ((a ^ (u k / b ^ (L + 1))) ^ b) ^ i.val

theorem spec_integral {E : Subfield ℝ} {m D : ℕ} (v : Fin m → Fin (D + 1) → ℕ → E)
    (a : E) (u : ℕ → ℕ) (b L : ℕ) (ha : (a : ℝ) = t)
    (hv : ∀ i j k, IsIntegral ℤ (v i j k)) (k : ℕ) (j : Fin (D + 1)) :
    IsIntegral ℤ (spec v a u b L k j) := by
  unfold spec
  exact IsIntegral.sum _ (fun i _ => (hv i j k).mul ((((t_integral a ha).pow _).pow _).pow _))

theorem spec_eval {E : Subfield ℝ} {m D : ℕ} (v : Fin m → Fin (D + 1) → ℕ → E)
    (a : E) (u : ℕ → ℕ) (b L : ℕ) (ha : (a : ℝ) = t)
    (P : Fin m → Fin (D + 1) → H) (hv : ∀ i j, P i j = mk (fun k => (v i j k : ℝ))) :
    mk (fun k => ∑ j, (spec v a u b L k j : ℝ) * tail u k ^ j.val) =
      evalAux P ((mk fun k => t ^ (u k / b ^ (L + 1))) ^ b) (mk (tail u)) := by
  let Z (k : ℕ) := (t ^ (u k / b ^ (L + 1))) ^ b
  have he (k : ℕ) :
      (∑ j, (spec v a u b L k j : ℝ) * tail u k ^ j.val) =
      ∑ i, ∑ j, (v i j k : ℝ) * (Z k) ^ i.val * (tail u k) ^ j.val := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Fin (D + 1)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change E.subtype (∑ i, v i j k * ((a ^ (u k / b ^ (L + 1))) ^ b) ^ i.val) * _ = _
    simp only [map_sum, map_mul, map_pow, Subfield.subtype_apply, ha, Finset.sum_mul, Z]
  let A (i : Fin m) (j : Fin (D + 1)) (k : ℕ) :=
    (v i j k : ℝ) * (Z k) ^ i.val * (tail u k) ^ j.val
  have hsum : (fun k => ∑ j, (spec v a u b L k j : ℝ) * tail u k ^ j.val) =
      ∑ i, ∑ j, A i j := by
    funext k
    simp only [Finset.sum_apply]
    exact he k
  rw [hsum]
  simp only [map_sum, evalAux]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by rw [hv]; rfl)

theorem scale_mem (u : ℕ → ℕ) (hu : StrictMono u) (d : ℕ) :
    (mk fun k => t ^ (u k / d)) ∈ S u hu := by
  apply mem_iff.mpr
  refine slow_of_abs_le_const u hu (c := 1) ?_
  rw [abs_of_pos (germ_scale_pos u d)]
  exact mk_le_iff.mpr (Eventually.of_forall fun k =>
    pow_le_one₀ t_pos.le t_lt_one.le)

end
end Kepler.Moving
