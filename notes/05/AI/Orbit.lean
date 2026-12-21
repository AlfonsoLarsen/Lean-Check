module
public import AI.Recover
public import AI.Small
public import AI.SignsTails
public import AI.Limit

/-! The two signed coordinates in an ultrafilter. -/
@[expose] public section
open Filter Topology Kepler.Moving Star MvPolynomial Seam
namespace SeamAI
noncomputable section
variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}
  {σ : ℕ → E} {A b : ℕ}

def orbit (U : Ultrafilter ℕ) (α : E) (u : ℕ → ℕ) (σ : ℕ → E) (i : ℕ)
    (j : Fin 2) : H U E := Seam.mk U (fun k => prefZ α u σ (k+i) j)

lemma orbit_step (U : Ultrafilter ℕ) (α : E) (u : ℕ → ℕ)
    (hs : ∀ k, σ k = 1 ∨ σ k = -1) (i : ℕ) :
    ∃ t : Fin 2, ∀ j, orbit U α u σ (i+1) j = orbit U α u σ i j +
      if j = t then (orbit U α u σ i 0 + orbit U α u σ i 1) * atom U α u i else 0 := by
  let f := fun k : ℕ => (if σ (k+i) = 1 then 0 else 1 : Fin 2)
  obtain ⟨t,_,ht⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
    (P := fun t k => f k = t) ((Set.range f).toFinite)).mp
      (Eventually.of_forall fun k => ⟨f k,Set.mem_range_self k,rfl⟩)
  refine ⟨t, fun j => ?_⟩
  unfold orbit atom
  rw [← map_add, ← map_mul, ← map_zero (Seam.mk U), ← apply_ite (Seam.mk U), ← map_add]
  apply mk_eq.mpr
  filter_upwards [ht] with k hk
  simp only [Pi.add_apply, ← Nat.add_assoc, prefZ_step_sum α u hs (k+i), ← hk, f]
  split <;> split <;> simp_all only [Pi.mul_apply, Pi.add_apply, Pi.zero_apply]

lemma orbit_mem (g : Frame U u) (ha1 : ‖(α:ℂ)‖ < 1)
    (hs : ∀ k, σ k = 1 ∨ σ k = -1) (i : ℕ) (j : Fin 2) :
    orbit U α u σ i j ∈ S g E := by
  have hl := (prefZ_limit ha1 g.mono hs j).comp (tendsto_add_atTop_nat i)
  exact (mem_S g).mpr (slow_const g _
    ((hl.norm.eventually (ge_mem_nhds (lt_add_one _))).filter_mono g.up))

lemma orbit_unit (g : Frame U u) (ha1 : ‖(α:ℂ)‖ < 1)
    (σ : ℕ → E) (i : ℕ) :
    (orbit U α u σ i 0 + orbit U α u σ i 1)⁻¹ ∈ S g E ∧
      orbit U α u σ i 0 + orbit U α u σ i 1 ≠ 0 := by
  unfold orbit
  rw [← map_add]
  have hlim : Tendsto (fun k => ((prefZ α u σ (k+i) 0 + prefZ α u σ (k+i) 1 : E):ℂ))
      atTop (𝓝 (2 * signsP (α:ℂ) u)) := by
    simp only [prefZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Subfield.coe_add,
      add_add_sub_cancel, two_mul]
    convert ((prefP_limit ha1 g.mono).add (prefP_limit ha1 g.mono)).comp
      (tendsto_add_atTop_nat i) using 1
    funext k
    simp only [Function.comp_apply]
  exact (unit_lim g hlim (mul_ne_zero (by norm_num) (signs_nonzero ha1 g.mono g.pos))).2

variable [NumberField E]
lemma grid_atom (g : Frame U u) (ha : α ≠ 0) (hb : 2 ≤ b)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((A:ℝ)/b)))
    {L i : ℕ} (hi : i ≤ L) :
    ∃ c ∈ subK g E, c ≠ 0 ∧ atom U α u i = scale U α u (b^L)^(A^i*b^(L-i))*c := by
  have hb0 : 0 < b := by omega
  have he : (↑(A^i*b^(L-i) : ℕ):ℝ) / (↑(b^L : ℕ):ℝ) = ((A:ℝ)/b)^i := by
    push_cast
    rw [div_pow, show (b:ℝ)^L = (b:ℝ)^i * (b:ℝ)^(L-i) by
      rw [← pow_add,Nat.add_sub_of_le hi]]
    exact mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb0.ne'))
  have hr := ratio_steps g.pos hl i
  rw [← he] at hr
  exact profile_factor g ha (pow_pos hb0 _) hr

lemma grid_scale (g : Frame U u) (ha : α ≠ 0) {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    ∃ c ∈ subK g E, c ≠ 0 ∧ scale U α u q = scale U α u (q*d)^d*c := by
  have he : (1:ℝ)/q = d / (↑(q*d : ℕ):ℝ) := by
    push_cast
    field_simp
  have h := quotient_ratio g.mono g.pos hq
  rw [he] at h
  exact profile_factor g ha (Nat.mul_pos hq hd) h

lemma fine_gap (hab : b < A) (hb : 2 ≤ b) {L i : ℕ} (hL : 2 ≤ L) (hi : i ≤ L) :
    (↑(A^i * b^(L-i)+1 : ℕ):ℝ) / (↑(b^L : ℕ):ℝ) < ((A:ℝ)/b)^(i+1) := by
  have hb0 : 0 < b := by omega
  have hle : b^L ≤ A^i*b^(L-i) := by
    calc
    _ = b^i*b^(L-i) := by rw [← pow_add,Nat.add_sub_of_le hi]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab.le _)
  have hb' : b < A^i*b^(L-i) := lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (a:=b) hb (by omega : 1<L)) hle
  have hfast : (A^i*b^(L-i)+1)*b < A^i*b^(L-i)*A := by
    nlinarith only [hb', Nat.mul_le_mul_left (A^i*b^(L-i)) (show b+1 ≤ A from hab)]
  rw [pow_succ,div_pow]
  have he : (A:ℝ)^i/(b:ℝ)^i = (↑(A^i*b^(L-i) : ℕ):ℝ) / (↑(b^L : ℕ):ℝ) := by
    push_cast
    rw [show (b:ℝ)^L = (b:ℝ)^i * (b:ℝ)^(L-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
    exact (mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb0.ne'))).symm
  rw [he, div_mul_div_comm]
  field_simp
  exact_mod_cast hfast
end
end SeamAI
