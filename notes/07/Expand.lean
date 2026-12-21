module
public import Coeff
public import Budget

@[expose] public section


/-! All the contributions of a bivariate integer polynomial evaluated
on two finite seam expansions. The scalar before each power of ten
is rational with a common denominator. -/
open Filter Topology Finset
noncomputable section
namespace Seam
def partialValue (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (N : ℕ) : ℝ :=
  ∑ r ∈ s, (p r : ℝ) * (atCut (coeff 0) 0 N ^ r.1 * atCut (coeff 1) 1 N ^ r.2)

def factor {N : ℕ} {r : ℕ × ℕ} (p : ℕ × ℕ → ℤ) (w : Word N r) : ℝ :=
  (p r : ℝ) * ((∏ i, coeff 0 (w.1 i).val) * (∏ i, coeff 1 (w.2 i).val))

theorem expansion (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (N : ℕ) :
    partialValue s p N = ∑ i : Words s N, factor p i.2 / (10:ℝ)^expo i.2 := by
  classical
  unfold partialValue
  rw [Fintype.sum_sigma, ← Finset.sum_attach]
  change (∑ r : ↥s, (p r.val : ℝ) * (atCut (coeff 0) 0 N ^ r.val.1 *
    atCut (coeff 1) 1 N ^ r.val.2)) = _
  refine sum_congr rfl ?_
  intro t _
  unfold atCut
  rw [Fintype.sum_pow, Fintype.sum_pow, Fintype.sum_mul_sum, Finset.mul_sum,
      Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro b _
  unfold factor expo
  simp only [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, pow_add, div_mul_div_comm,
    mul_div_assoc]

theorem factor_pos {N : ℕ} {r : ℕ × ℕ} (p : ℕ × ℕ → ℤ) (w : Word N r)
    (hp : 0 < p r * (-1 : ℤ)^(degree r))
    (h0 : ∀ i, 0 < (w.1 i).val) (h1 : ∀ i, 0 < (w.2 i).val) :
    0 < factor p w := by
  have hu : 0 < ∏ i, -coeff 0 (w.1 i).val :=
    prod_pos fun i _ => neg_pos.mpr (coeff_good 0 (by decide) _ (h0 i))
  have hv : 0 < ∏ i, -coeff 1 (w.2 i).val :=
    prod_pos fun i _ => neg_pos.mpr (coeff_good 1 (by decide) _ (h1 i))
  have hp' : 0 < (p r : ℝ) * (-1 : ℝ)^(degree r) := by exact_mod_cast hp
  convert mul_pos hp' (mul_pos hu hv) using 1
  unfold factor degree
  rw [Finset.prod_neg, Finset.prod_neg, card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fin, pow_add]
  have h (k : ℕ) : (-1 : ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; simp
  linear_combination
    -(p r:ℝ) * (∏ i, coeff 0 (w.1 i).val) * (∏ i, coeff 1 (w.2 i).val) *
      ((-1:ℝ)^r.2)^2 * h r.1 -
    (p r:ℝ) * (∏ i, coeff 0 (w.1 i).val) * (∏ i, coeff 1 (w.2 i).val) * h r.2

theorem factor_bound {N : ℕ} {r : ℕ × ℕ} (p : ℕ × ℕ → ℤ) (w : Word N r)
    {H d : ℕ} (hp : (p r).natAbs ≤ H) (hd : degree r ≤ d) :
    |factor p w| ≤ (H:ℝ) * 100^d := by
  have hp' : |(p r:ℝ)| ≤ (H:ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hp
  have hprod (n m : ℕ) (hm : m ≤ 1) (f : Fin n → Ix N) :
      |∏ i, coeff m (f i).val| ≤ (100:ℝ)^n := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _ : Fin n, (100:ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => coeff_bound m hm _)
      _ = _ := by simp
  unfold factor
  rw [abs_mul, abs_mul]
  refine mul_le_mul hp' ?_ (by positivity) (by positivity)
  apply (mul_le_mul (hprod _ 0 (by decide) w.1) (hprod _ 1 (by decide) w.2)
    (by positivity) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hd

theorem factor_den {N : ℕ} {r : ℕ × ℕ} (p : ℕ × ℕ → ℤ) (w : Word N r)
    {d : ℕ} (hd : degree r ≤ d) :
    ∃ a : ℤ, (a:ℝ) = factor p w * (rowDen N : ℝ)^d := by
  have hp (m n : ℕ) (hm : m ≤ 1) (f : Fin n → Ix N) :
      ∃ z : ℤ, (z:ℝ) = (∏ i, coeff m (f i).val) * (rowDen N : ℝ)^n := by
    choose a ha using coeff_den m hm N
    refine ⟨∏ i, a (f i), ?_⟩
    have hq : (rowDen N : ℝ) ≠ 0 := by exact_mod_cast (common_pos N).ne'
    simp only [Int.cast_prod, ha, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [div_mul_cancel₀ _ (pow_ne_zero n hq)]
  obtain ⟨a,ha⟩ := hp 0 _ (by decide) w.1
  obtain ⟨b,hb⟩ := hp 1 _ (by decide) w.2
  refine ⟨p r * (a*b) * (rowDen N : ℤ)^(d-degree r), ?_⟩
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, ha, hb]
  unfold factor
  conv_rhs => rw [← Nat.add_sub_of_le hd, pow_add]
  unfold degree
  rw [pow_add]
  ring

end Seam
