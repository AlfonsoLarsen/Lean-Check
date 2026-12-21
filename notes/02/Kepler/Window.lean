module

public import Kepler.FirstOmitted
public import Kepler.Indices
public import Kepler.Binet
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Aproximación polinómica de una ventana de Fibonacci

La variable se evalúa en el cuadrado de la escala pequeña. Los pesos del
bloque son pares y el primer peso exterior es impar. Cada término de Binet
se trunca conservando el signo fijado por el índice original.
-/

@[expose] public section

open Filter Topology Polynomial Finset

noncomputable section
namespace Kepler.Fib

variable {K : Subfield ℝ}

def windowTerm (a : K) (L k₀ j : ℕ) : Polynomial K :=
  C (a ^ offset L k₀ j) * X ^ (weight L j / 2) *
    ∑ i ∈ range (weight L (L + 1) + 1),
      (C ((-1 : K) ^ idx (k₀ + j) * a ^ (2 * offset L k₀ j)) * X ^ weight L j) ^ i

/-- El polinomio es fijo para todas las ventanas de la misma clase. -/
def windowPoly (a : K) (L k₀ : ℕ) : Polynomial K :=
  ∑ j ∈ range (L + 1), windowTerm a L k₀ j

def truncBinet (p w : ℕ) : ℝ :=
  t ^ p * ∑ i ∈ range (w + 1), ((-1 : ℝ) ^ p * t ^ (2 * p)) ^ i

theorem eval_windowTerm {a : K} {L j k k₀ : ℕ} (ha : (a : ℝ) = t)
    (hj : j ≤ L) (hoff : offset L k j = offset L k₀ j)
    (hpar : idx (k + j) % 2 = idx (k₀ + j) % 2) :
    (((windowTerm a L k₀ j).eval (a ^ (2 * step L k)) : K) : ℝ) =
      truncBinet (idx (k+j)) (weight L (L+1)) := by
  have hp : (-1 : ℝ) ^ idx (k₀ + j) = (-1 : ℝ) ^ idx (k + j) := by
    rw [neg_one_pow_eq_pow_mod_two (idx (k₀+j)), ← hpar, ← neg_one_pow_eq_pow_mod_two]
  have h1 : offset L k₀ j + 2 * step L k * (weight L j / 2) = idx (k+j) := by
    rw [← hoff, idx_decomp k (Nat.le_succ_of_le hj),
      mul_comm 2 (step L k), mul_assoc, Nat.two_mul_div_two_of_even (weight_even hj), add_comm]
  have h2 : 2 * offset L k₀ j + 2 * (step L k * weight L j) = 2 * idx (k+j) := by
    rw [← hoff, idx_decomp k (Nat.le_succ_of_le hj)]
    ring
  change K.subtype ((windowTerm a L k₀ j).eval (a ^ (2 * step L k))) = _
  simp only [windowTerm, eval_mul, eval_finsetSum, eval_pow, eval_C, eval_X, eval_neg, eval_one,
    map_mul, map_pow, map_sum, map_neg, map_one, truncBinet]
  have hta : K.subtype a = t := ha
  rw [hta, ← pow_mul, ← pow_add, h1]
  simp only [hp, ← pow_mul, mul_assoc, ← pow_add, h2]

theorem eval_windowPoly {a : K} {L k k₀ : ℕ} (ha : (a : ℝ) = t)
    (hf : ∀ j : ℕ, j ≤ L + 1 → offset L k j = offset L k₀ j ∧
      idx (k + j) % 2 = idx (k₀ + j) % 2) :
    (((windowPoly a L k₀).eval (a ^ (2 * step L k)) : K) : ℝ) =
      ∑ j ∈ range (L + 1), truncBinet (idx (k+j)) (weight L (L+1)) := by
  change K.subtype ((windowPoly a L k₀).eval (a ^ (2 * step L k))) = _
  rw [windowPoly, eval_finsetSum, map_sum]
  apply sum_congr rfl
  intro j hj
  exact eval_windowTerm ha (Nat.le_of_lt_succ (mem_range.mp hj))
    (hf j (mem_range.mp hj).le).1 (hf j (mem_range.mp hj).le).2

theorem truncBinet_bound (p w m : ℕ) (hp : 0 < p) (hm : m ≤ p) :
    |(1 / (Nat.fib p : ℝ) / Real.sqrt 5 - truncBinet p w) / (t ^ m) ^ w| ≤
      t ^ m / (1 - t) := by
  let z : ℝ := (-1 : ℝ) ^ p * t ^ (2 * p)
  have hden : 1 - t ≤ 1 - z := denom_ge p hp
  have hd : 0 < 1 - z := (sub_pos.mpr t_lt_one).trans_le hden
  have hz : |z| ≤ t ^ m := by
    unfold z
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (pow_pos t_pos _)]
    exact pow_le_pow_of_le_one t_pos.le t_lt_one.le (by omega)
  have hgeom : t ^ p / (1 - z) - truncBinet p w = t ^ p * z ^ (w+1) / (1-z) := by
    rw [div_sub' hd.ne', truncBinet]
    congr 1
    change t ^ p - (1 - z) * (t ^ p * ∑ i ∈ range (w+1), z ^ i) = _
    rw [mul_comm (1 - z), mul_assoc, geom_sum_mul_neg]
    ring
  rw [binet_recip p hp, hgeom, abs_div, abs_of_pos (pow_pos (pow_pos t_pos _) w),
    abs_div, abs_of_pos hd, abs_mul, abs_of_pos (pow_pos t_pos _), abs_pow]
  have hu : t ^ p * |z| ^ (w + 1) ≤ (t ^ m) ^ (w + 1) :=
    (mul_le_of_le_one_left (pow_nonneg (abs_nonneg z) _) (pow_le_one₀ t_pos.le t_lt_one.le)).trans
      (pow_le_pow_left₀ (abs_nonneg z) hz _)
  rw [div_right_comm]
  apply le_trans _ (div_le_div_of_nonneg_left (pow_pos t_pos m).le (sub_pos.mpr t_lt_one) hden)
  apply div_le_div_of_nonneg_right _ hd.le
  rw [div_le_iff₀ (pow_pos (pow_pos t_pos _) w), ← pow_succ']
  exact hu


/-- La primera potencia ausente, de exponente impar, tiene coeficiente
no nulo. El resto geométrico interior desaparece en esta normalización. -/
theorem window_error {a : K} {L : ℕ} {σ : ℕ → ℕ}
    (ha : (a : ℝ) = t) (hσ : StrictMono σ)
    (hfreeze : ∀ n j : ℕ, j ≤ L + 1 → offset L (σ n) j = offset L (σ 0) j ∧
      idx (σ n + j) % 2 = idx (σ 0 + j) % 2) :
    Tendsto (fun n => (Y (σ n) -
      (((windowPoly a L (σ 0)).eval (a ^ (2 * step L (σ n))) : K) : ℝ)) /
      (t ^ step L (σ n)) ^ weight L (L+1)) atTop (𝓝 (t ^ offset L (σ 0) (L+1))) := by
  let w := weight L (L+1)
  let U (n : ℕ) := t ^ step L (σ n)
  have hu : Tendsto U atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one t_pos.le t_lt_one).comp
      ((step_tendsto L).comp hσ.tendsto_atTop)
  have hu' : Tendsto (fun n => U n / (1 - t)) atTop (𝓝 0) := by
    simpa using hu.div_const (1 - t)
  let err (j n : ℕ) :=
      (fibTerm (σ n + j) / Real.sqrt 5 - truncBinet (idx (σ n+j)) w) / (U n)^w
  have herr (j : ℕ) (hj : j ∈ range (L+1)) : Tendsto (err j) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hu'
    have hj' : j ≤ L + 1 := (mem_range.mp hj).le
    have hp : 0 < idx (σ n + j) := lt_of_lt_of_le (by decide : 0 < 2) (idx_ge_two _)
    have hm : step L (σ n) ≤ idx (σ n + j) :=
      (Nat.le_mul_of_pos_right _ (weight_pos L j)).trans (idx_bounds (σ n) hj').1
    exact truncBinet_bound _ _ _ hp hm
  have hs : Tendsto (fun n => ∑ j ∈ range (L+1), err j n) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (f := err) (a := fun _ => (0 : ℝ)) (range (L+1)) herr)
  have herrsum (n : ℕ) :
    (∑ j ∈ range (L+1), err j n) =
      ((∑ j ∈ range (L+1), fibTerm (σ n+j) / Real.sqrt 5) -
       ∑ j ∈ range (L+1), truncBinet (idx (σ n+j)) w) / (U n)^w := by
      rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
      simp only [err, div_eq_mul_inv]
  have hmain := (first_omitted L σ hσ hfreeze).add hs
  rw [add_zero] at hmain
  refine hmain.congr' (Filter.Eventually.of_forall fun n => ?_)
  change (Y (σ n) - ∑ j ∈ range (L+1), fibTerm (σ n+j) / Real.sqrt 5) / (U n)^w +
      (∑ j ∈ range (L+1), err j n) = _
  dsimp only
  rw [herrsum n, ← add_div, sub_add_sub_cancel, eval_windowPoly ha (hfreeze n)]

end Kepler.Fib
end
