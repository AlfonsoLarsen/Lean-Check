module
public import Rows.Defs
public import AI.Obstruction

/-! A finite choice of nonvanishing order passes to the ultrafilter.
Removing a common scale then gives nonvanishing over the coefficient field. -/
@[expose] public section
open Filter Seam Star SeamAI
namespace RowAI
noncomputable section
variable {ι : Type} [Fintype ι] {K T : Type} [Field K] [Field T]

private def liftCoeff (R : Ratio) (α : K) (s : ι → ℕ) (ν μ : ι →₀ ℕ) (M w j : ℕ) : K :=
  if tick R M j ∣ w then
    let m := w / tick R M j
    (tick R M j : K) * logWeight K s ν μ m * (α^m + (α^m)⁻¹ - 2)
  else 0

private lemma expand_logSum (R : Ratio) (α : K) (s : ι → ℕ) (ν μ : ι →₀ ℕ)
    (M : ℕ) (c : ℕ → K) (w : ℕ) :
    logSum R α s ν μ M c w =
      ∑ j ∈ Finset.range M, liftCoeff R α s ν μ M w j * c j ^ (w / tick R M j) := by
  unfold logSum
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : tick R M j ∣ w <;> simp only [liftCoeff, h, ite_true, ite_false, zero_mul]

private lemma map_liftCoeff (R : Ratio) (f : K →+* T) (α : K) (s : ι → ℕ)
    (ν μ : ι →₀ ℕ) (M w j : ℕ) :
    f (liftCoeff R α s ν μ M w j) = liftCoeff R (f α) s ν μ M w j := by
  simp only [liftCoeff, logWeight, apply_ite f, map_zero, map_sum, map_mul, map_add,
    map_sub, map_pow, map_inv₀, map_natCast, map_ofNat]

private lemma map_lift_logSum (R : Ratio) (f : K →+* T) (α : K) (s : ι → ℕ)
    (ν μ : ι →₀ ℕ) (M : ℕ) (c : ℕ → K) (w : ℕ) :
    f (logSum R α s ν μ M c w) = logSum R (f α) s ν μ M (fun j => f (c j)) w := by
  simp only [expand_logSum, map_sum, map_mul, map_pow, map_liftCoeff]

private lemma scale_lift_logSum (R : Ratio) (α : K) (s : ι → ℕ) (ν μ : ι →₀ ℕ)
    (M : ℕ) (z c : ℕ → K) (x : K) (w : ℕ)
    (hz : ∀ j < M, z j = c j * x ^ tick R M j) :
    logSum R α s ν μ M z w = logSum R α s ν μ M c w * x^w := by
  unfold logSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hd : tick R M j ∣ w
  · simp only [ite_eq_left hd, hz j (Finset.mem_range.mp hj), mul_pow, ← pow_mul,
      Nat.mul_div_cancel' hd, mul_assoc]
  · simp only [ite_eq_right hd, zero_mul]

variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ}

private lemma mk_lift_logSum (R : Ratio) (U : Ultrafilter ℕ) (α : E) (s : ι → ℕ)
    (ν μ : ι →₀ ℕ) (M : ℕ) (z : ℕ → ℕ → E) (w : ℕ) :
    Seam.mk U (fun k => logSum R α s ν μ M (fun j => z j k) w) =
      logSum R (Seam.mk U (fun _ => α)) s ν μ M (fun j => Seam.mk U (z j)) w := by
  let F : E →+* H U E := (Seam.mk U).comp (Pi.constRingHom ℕ E)
  have he : (fun k => logSum R α s ν μ M (fun j => z j k) w) =
      ∑ j ∈ Finset.range M, (fun _ : ℕ => liftCoeff R α s ν μ M w j) *
        (z j) ^ (w / tick R M j) := by
    funext k
    simp only [expand_logSum, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
  rw [he, map_sum, expand_logSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow]
  exact congrArg (fun d : H U E => d * (Seam.mk U (z j)) ^ (w / tick R M j))
    (map_liftCoeff R F α s ν μ M w j)

theorem lift_logSum (R : Ratio) [NumberField E] (g : Frame U u) (α : E) (a : subK g E)
    (ha : (a : H U E) = Seam.mk U (fun _ => α))
    (s : ι → ℕ) (ν μ : ι →₀ ℕ) (M L : ℕ) (c : ℕ → subK g E) (x : H U E)
    (hc : ∀ j < M, atom U α u (L+j) = (c j : H U E) * x ^ tick R M j)
    (h : ∀ v : ℕ → ℕ, (∀ j, 2 ≤ v j) →
      ∃ w, w < R.p^M ∧ ¬ R.q^M ∣ w ∧ logSum R α s ν μ M (fun j => α^(v j)) w ≠ 0)
    (hp : ∀ k, 2 ≤ u k) :
    ∃ w, w < R.p^M ∧ ¬ R.q^M ∣ w ∧ logSum R a s ν μ M c w ≠ 0 := by
  let z := fun j k : ℕ => α ^ u (k + (L+j))
  let P := fun w k : ℕ => ¬ R.q^M ∣ w ∧ logSum R α s ν μ M (fun j => z j k) w ≠ 0
  have hev : ∀ᶠ k in (U : Filter ℕ), ∃ w ∈ (↑(Finset.range (R.p^M)) : Set ℕ), P w k := by
    refine Eventually.of_forall fun k => ?_
    obtain ⟨w,hw,hd,hn⟩ := h (fun j => u (k + (L+j))) (fun _ => hp _)
    exact ⟨w, Finset.mem_range.mpr hw, hd, hn⟩
  obtain ⟨w,hw,hn⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U) (P := P)
    (Finset.range (R.p^M)).finite_toSet).mp hev
  obtain ⟨_,h₀⟩ := hn.exists
  refine ⟨w, Finset.mem_range.mp hw, h₀.1, ?_⟩
  have hne : Seam.mk U (fun k => logSum R α s ν μ M (fun j => z j k) w) ≠ 0 := by
    intro he
    have he' := mk_eq.mp (show Seam.mk U (fun k =>
      logSum R α s ν μ M (fun j => z j k) w) = Seam.mk U (fun _ => (0 : E)) from he)
    obtain ⟨k,hk,hk'⟩ := (hn.and he').exists
    exact hk.2 hk'
  rw [mk_lift_logSum R U α s ν μ M z w, ← ha, scale_lift_logSum R (a : H U E) s ν μ M
    (fun j => Seam.mk U (z j)) (fun j => (c j : H U E)) x w hc] at hne
  intro hzero
  have hm : (subK g E).subtype (logSum R a s ν μ M c w) =
      logSum R (a : H U E) s ν μ M (fun j => (c j : H U E)) w :=
    map_lift_logSum R (subK g E).subtype a s ν μ M c w
  rw [hzero, map_zero] at hm
  exact hne (by rw [← hm, zero_mul])

end
end RowAI
