module

public import PolySeam.Words
public import PolySeam.Window

@[expose] public section

/-! # Error of a common quadratic cutoff after rescaling by the target -/

namespace PolySeam
open Filter Topology

variable {ι : Type} {b : ℕ} (S : ι → Stream b)

/-- One stream retains at least `n` unused digits after the target position. -/
theorem cut_error_one (hb : 1 < b) (l : List (ι × ℤ)) (i : ι) :
    Tendsto (fun n : ℕ => (b : ℝ) ^ target S l n * ((S i).x - cut S (n^2) i))
      atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < b := zero_lt_one.trans hb'
  obtain ⟨C, hC, _, hbound⟩ := (S i).bound
  have ht : Tendsto (fun n : ℕ => C / (b : ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb')
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [cutoff_margin S hb l 1 i] with n hn
  rw [pow_one] at hn
  simp only [Function.comp_apply, abs_mul, abs_of_pos (pow_pos hpos _)]
  have hlen := pow_le_pow_right₀ hb'.le hn
  calc
    _ ≤ (b : ℝ) ^ target S l n * (C / (b : ℝ) ^ (S i).len (n^2)) :=
      mul_le_mul_of_nonneg_left (hbound (n^2)) (by positivity)
    _ ≤ (b : ℝ) ^ target S l n * (C / (b : ℝ) ^ (target S l n + n)) := by
      gcongr
    _ = C / (b : ℝ) ^ n := by
      rw [pow_add]
      field_simp

/-- Unscaled convergence is the empty-target case. -/
theorem cut_tendsto (hb : 1 < b) (i : ι) :
    Tendsto (fun n : ℕ => cut S (n^2) i) atTop (𝓝 (S i).x) := by
  have h := (tendsto_const_nhds (x := (S i).x)).sub (cut_error_one S hb [] i)
  simpa [target, cost, realize] using h

/-- The product estimate allows repeated indices as well as the empty word. -/
theorem cut_error_prod (hb : 1 < b) (l : List (ι × ℤ)) (t : List ι) :
    Tendsto (fun n : ℕ => (b : ℝ) ^ target S l n *
      ((t.map (fun i => (S i).x)).prod - (t.map (cut S (n^2))).prod))
      atTop (𝓝 0) := by
  induction t with
  | nil => simp
  | cons i t ih =>
    have h := ((cut_error_one S hb l i).mul_const (t.map (fun j => (S j).x)).prod).add
      ((cut_tendsto S hb i).mul ih)
    rw [zero_mul, mul_zero, add_zero] at h
    refine h.congr' (.of_forall fun n => ?_)
    simp only [List.map_cons, List.prod_cons]
    ring

/-- The polynomial evaluation error at cutoff `n²` is negligible relative to
the factor `b^(-target)`. Only the finite support of the polynomial is needed. -/
theorem cut_error (hb : 1 < b) (l : List (ι × ℤ)) (s : Finset (List ι)) (p : List ι → ℤ) :
    Tendsto (fun n : ℕ => (b : ℝ) ^ target S l n *
      ((∑ t ∈ s, (p t : ℝ) * (t.map (fun i => (S i).x)).prod) -
        ∑ t ∈ s, (p t : ℝ) * (t.map (cut S (n^2))).prod)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum s (fun t _ => (cut_error_prod S hb l t).const_mul (p t : ℝ))
  simp only [mul_zero, Finset.sum_const_zero] at h
  refine h.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end PolySeam
