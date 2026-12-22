module
public import Setup

@[expose] public section

/-! # Simultaneous substitution at a finite cut

We retain all possible indices, including those from empty blocks.
The fixed support is arbitrary and the coefficients may depend on N.
-/

open Filter Topology Finset
open Seam (Small scale len)
noncomputable section
namespace PowerSeam

theorem width_huge (m c : ℕ) (hc : 2*(m+1) ≤ c) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, M * scale N ≤ len m (c*N) := by
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 10 by norm_num)).eventually (eventually_gt_atTop (M:ℝ))).exists
  have hj' : (M:ℝ) < ((m:ℝ)+1)*1*(10:ℝ)^(j:ℤ) := by
    rw [zpow_natCast, mul_one]
    exact hj.trans_le (le_mul_of_one_le_left (by positivity) (by linarith [show (0:ℝ) ≤ m by positivity]))
  have ht := len_lim_z m 0 1 (by norm_num) (by simp) (j:ℤ)
  filter_upwards [ht.eventually_const_lt hj', eventually_ge_atTop j,
    Seam.Window.scale_pos] with N hN hjN hp
  have hh := (lt_div_iff₀ hp).mp hN
  simp only [Seam.Window.shift, ← Int.natCast_add, Int.toNat_natCast, add_zero] at hh
  refine le_trans (by exact_mod_cast hh.le : M * scale N ≤ len m ((m+1)*(N+j))) (len_mono m ?_)
  calc
    (m+1)*(N+j) ≤ (m+1)*(2*N) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(m+1)*N := by ring
    _ ≤ c*N := Nat.mul_le_mul_right _ hc

theorem cut_eq (P : DataSet) (n c N : ℕ) :
    cut P n c N = seamCut (n-1) (P (n-1)).u (c*N) := by
  have hh : cut P n c N =
      ∑ h ∈ range (c*N+1), coeff P n h / (10:ℝ)^len (n-1) h :=
    Fin.sum_univ_eq_sum_range (fun h => coeff P n h / (10:ℝ)^len (n-1) h) _
  have hz : len (n-1) 0 = 0 := by simp [len, Digital.Blocks.width]
  rw [hh, sum_range_succ', hz, pow_zero, div_one, add_comm] <;> rfl

theorem cut_small (P : DataSet) (n c : ℕ) (hc : 2*(n-1+1) ≤ c) :
    Small (fun N => digits n - cut P n c N) := by
  intro M
  obtain ⟨K,hK⟩ := exists_nat_ge ((P (n-1)).bound : ℝ)
  filter_upwards [width_huge (n-1) c hc (M+1), eventually_ge_atTop K] with N hN hNK
  have hk : K ≤ 10 ^ (scale N) :=
    (hNK.trans (Nat.le_mul_of_pos_right N (by positivity : 0 < (10 : ℕ)^N))).trans
      (Nat.lt_pow_self (a := 10) (by decide)).le
  have hb : ((P (n-1)).bound : ℝ) ≤ (10:ℝ)^scale N := hK.trans (by exact_mod_cast hk)
  have he := (P (n-1)).truncation (c*N)
  rw [cut_eq, digits, abs_sub_comm, abs_of_nonneg he.1]
  refine he.2.trans ?_
  calc
    _ ≤ (10:ℝ)^scale N / 10^len (n-1) (c*N) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ (10:ℝ)^scale N / 10^((M+1) * scale N) :=
      div_le_div₀ (by positivity) le_rfl (by positivity) (pow_le_pow_right₀ (by norm_num) hN)
    _ = _ := by rw [add_mul, one_mul, pow_add]; field_simp

private lemma absorb_factor {u : ℕ → ℝ} (h : Small u)
    (C : ℝ) (M : ℕ) :
    ∀ᶠ N in atTop, C * |u N| ≤ 1 / (10 : ℝ)^(M * scale N) := by
  obtain ⟨K, hK⟩ := exists_nat_ge C
  filter_upwards [h (M + 1), eventually_ge_atTop K] with N hN hNK
  have hk : K ≤ 10 ^ (scale N) :=
    (hNK.trans (Nat.le_mul_of_pos_right N (by positivity : 0 < (10 : ℕ)^N))).trans
      (Nat.lt_pow_self (a := 10) (by decide)).le
  have hc : C ≤ (10 : ℝ)^scale N := hK.trans (by exact_mod_cast hk)
  calc
    _ ≤ (10 : ℝ)^scale N * |u N| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ (10 : ℝ)^scale N * (1 / 10^((M+1) * scale N)) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by
      rw [add_mul, one_mul, pow_add]
      field_simp

private lemma add_small {u v : ℕ → ℝ} (hu : Small u) (hv : Small v) :
    Small (fun N => u N + v N) := by
  intro M
  filter_upwards [absorb_factor hu 2 M, absorb_factor hv 2 M] with N hN hN'
  exact (abs_add_le _ _).trans (by linarith)

private lemma mul_small {u v : ℕ → ℝ} {C : ℝ} (hu : Small u)
    (hv : ∀ᶠ N in atTop, |v N| ≤ C) : Small (fun N => u N * v N) := by
  intro M
  filter_upwards [absorb_factor hu C M, hv] with N hN hN'
  rw [abs_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_right hN' (abs_nonneg _)).trans hN

private lemma mul_diff_small {x y : ℝ} {X Y : ℕ → ℝ}
    (hx : Small (fun N => x - X N)) (hy : Small (fun N => y - Y N)) :
    Small (fun N => x*y - X N * Y N) := by
  have hX : ∀ᶠ N in atTop, |X N| ≤ |x| + 1 := by
    filter_upwards [hx 0] with N hn
    simp only [zero_mul, pow_zero, div_one] at hn
    have ht := abs_add_le (X N - x) x
    rw [sub_add_cancel, abs_sub_comm] at ht
    linarith
  have hy' : ∀ᶠ _N : ℕ in atTop, |y| ≤ |y| := Eventually.of_forall fun _ => le_rfl
  have hs := add_small (mul_small hx (v := fun _ => y) hy') (mul_small hy hX)
  convert hs using 1
  funext N
  ring

private lemma const_diff_small (x : ℝ) : Small (fun _ => x - x) := by
  intro M
  exact Eventually.of_forall fun N => by rw [sub_self, abs_zero]; positivity

private lemma pow_diff_small {x : ℝ} {X : ℕ → ℝ}
    (hx : Small (fun N => x - X N)) (k : ℕ) :
    Small (fun N => x^k - (X N)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const_diff_small 1
  | succ k ih =>
    simp only [pow_succ]
    exact mul_diff_small (X := fun N => X N ^ k) ih hx

private lemma sum_small {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ)
    (h : ∀ i, Small (u i)) : Small (fun N => ∑ i ∈ s, u i N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa only [sub_self] using const_diff_small 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add_small (h i) ih

private lemma prod_diff_small {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (X : ι → ℕ → ℝ)
    (h : ∀ i, Small (fun N => x i - X i N)) :
    Small (fun N => (∏ i ∈ s, x i) - ∏ i ∈ s, X i N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact const_diff_small 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact mul_diff_small (X := X i) (Y := fun N => ∏ j ∈ s, X j N) (h i) ih

theorem monomial_errors (S : Finset ℕ) (s : Finset (ℕ → ℕ))
    (P : DataSet) (c : ℕ) (hc : ∀ n ∈ S, 2*(n-1+1) ≤ c) :
    Small (fun N => ∑ r ∈ s, |monoVal S digits r - monoVal S (fun n => cut P n c N) r|) := by
  apply sum_small s (fun r N => |monoVal S digits r - monoVal S (fun n => cut P n c N) r|)
  intro r M
  have h := prod_diff_small (univ : Finset ↥S)
    (fun n => (digits n.val)^(r n.val))
    (fun n N => (cut P n.val c N)^(r n.val))
    (fun n => pow_diff_small (cut_small P n.val c (hc n.val n.property)) (r n.val))
  simpa only [monoVal, abs_abs] using h M

/-- A single additional power of the scale absorbs the entire height budget. -/
theorem uniform_small (S : Finset ℕ) (s : Finset (ℕ → ℕ)) (P : DataSet)
    (c : ℕ) (hc : ∀ n ∈ S, 2*(n-1+1) ≤ c) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : (ℕ → ℕ) → ℤ, (∀ r ∈ s, (p r).natAbs ≤ 10^Seam.scale N) →
      |poly S s p digits - poly S s p (fun n => cut P n c N)| ≤
        1 / (10:ℝ)^(M * Seam.scale N) := by
  filter_upwards [monomial_errors S s P c hc (M+1)] with N hN
  intro p hp
  let err (r : ℕ → ℕ) := monoVal S digits r - monoVal S (fun n => cut P n c N) r
  have hs : (∑ r ∈ s, |err r|) ≤ 1 / (10 : ℝ)^((M+1) * scale N) :=
    (le_abs_self _).trans hN
  unfold poly
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ s).trans ?_
  calc
    _ ≤ (10 : ℝ)^scale N * (∑ r ∈ s, |err r|) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro r hr
      rw [← mul_sub, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hp r hr
    _ ≤ (10 : ℝ)^scale N * (1 / 10^((M+1) * scale N)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [add_mul, one_mul, pow_add]
      field_simp

end PowerSeam
end

#print axioms PowerSeam.width_huge
#print axioms PowerSeam.cut_small
#print axioms PowerSeam.uniform_small
