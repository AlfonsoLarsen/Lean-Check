module
public import PolySeam.Scale
public import PolySeam.CutError
public import PolySeam.Bounds

@[expose] public section
/-! # Uniform control of all integer coefficients up to the permitted height -/
noncomputable section
namespace PolySeam
open Filter Topology Finset
variable {ι : Type} {b : ℕ} (S : ι → Stream b)

private theorem large_cut_error (hb : 1 < b) (M : ℕ) (t : List ι) :
    Tendsto (fun n : ℕ => (b:ℝ)^(M*(n*b^n)) *
      ((t.map (fun i => (S i).x)).prod - (t.map (cut S (n^2))).prod)) atTop (𝓝 0) := by
  cases t with
  | nil => simp
  | cons i t =>
    obtain ⟨k,hk⟩ := ((S i).large.eventually (eventually_gt_atTop (M:ℝ))).exists
    have ht := (cut_error_prod S hb [(i,k)] (i::t)).abs
    rw [abs_zero] at ht
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [((S i).first hb k).eventually_const_lt hk,
      eventually_gt_atTop (0:ℕ)] with n hn hn'
    have hp : 0 < radixScale b n := by unfold radixScale; positivity
    have hle : M*(n*b^n) ≤ target S [(i,k)] n := by
      have h := ((lt_div_iff₀ hp).mp hn).le
      unfold radixScale at h
      simpa [target,realize,cost] using (show M*(n*b^n) ≤ (S i).len (widthAt (S i).d k n) by
        exact_mod_cast h)
    simp only [Function.comp_apply,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hb.le) hle) (abs_nonneg _)

theorem uniform_truncation (hb : 1 < b) (M : ℕ) (s : Finset (List ι)) :
    ∀ᶠ n : ℕ in atTop, ∀ g R : ℕ, R ≤ M*(n*b^n) → 1 ≤ g → ∀ p : List ι → ℤ,
      (∀ t ∈ s, |(p t : ℝ)| ≤ (b:ℝ)^g) →
      |∑ t ∈ s, (p t : ℝ) * (t.map (fun i => (S i).x)).prod| * (b:ℝ)^(M*(n*b^n)) ≤ 1 →
      |(b:ℝ)^R * (∑ t ∈ s, (p t : ℝ) * (t.map (cut S (n^2))).prod)| ≤ (b:ℝ)^(2*g) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have h := tendsto_finsetSum s (fun t _ => (large_cut_error S hb M t).abs)
  simp only [abs_zero, sum_const_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one] with n hn
  intro g R hR hg p hp hval
  let X := M*(n*b^n)
  let v (t : List ι) := (t.map (fun i => (S i).x)).prod
  let w (t : List ι) := (t.map (cut S (n^2))).prod
  let V := ∑ t ∈ s, (p t : ℝ) * v t
  let W := ∑ t ∈ s, (p t : ℝ) * w t
  have herr : |(b:ℝ)^X * (V-W)| ≤ (b:ℝ)^g := by
    unfold V W
    rw [← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hn.le (show (0:ℝ) ≤ (b:ℝ)^g by positivity)).trans
      (le_of_eq (mul_one _)))
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    change |(b:ℝ)^X * ((p t:ℝ) * v t - (p t:ℝ) * w t)| ≤
      (b:ℝ)^g * |(b:ℝ)^X * (v t - w t)|
    rw [← mul_sub,mul_left_comm,abs_mul]
    exact mul_le_mul_of_nonneg_right (hp t ht) (abs_nonneg _)
  have hb2 : (2:ℝ) ≤ (b:ℝ)^g := by
    exact le_trans (show (2:ℝ) ≤ b by exact_mod_cast hb)
      (by simpa using pow_le_pow_right₀ hb'.le hg)
  have hv : |(b:ℝ)^X * V| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^X),mul_comm]
    exact hval
  change |(b:ℝ)^R * W| ≤ _
  calc
    _ ≤ |(b:ℝ)^X * W| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^X),
        abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^R)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb'.le hR) (abs_nonneg _)
    _ = |(b:ℝ)^X * V - (b:ℝ)^X * (V-W)| := by rw [mul_sub,sub_sub_cancel]
    _ ≤ 1 + (b:ℝ)^g := (abs_sub _ _).trans (add_le_add hv herr)
    _ ≤ _ := by rw [two_mul,pow_add]; nlinarith

theorem uniform_size [Fintype ι] [DecidableEq ι] (hb : 1 < b) {δ : ℝ} (hδ : 0 < δ)
    (s : Finset (List ι)) (q : ℕ) (hq : ∀ t ∈ s, t.length ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ p : List ι → ℤ,
      (∀ t ∈ s, |(p t : ℝ)| ≤ (b:ℝ)^margin b δ n) →
      ∑ v ∈ terms (n^2) s, |coeff S p v| ≤ (b:ℝ)^(2*margin b δ n) := by
  obtain ⟨C,hC,hbound⟩ := amplitude_upper S s (fun _ => 1) q
  filter_upwards [gap_budget hb s q hq C 1 hC zero_lt_one, margin_large hb hδ 6] with n h hn
  intro p hp
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb.le
  have ht := (h 1 (Nat.one_le_pow _ b (by omega))).1
  rw [Nat.cast_one,mul_one] at ht
  have hcard : ((terms (n^2) s).card:ℝ) * C ≤ (b:ℝ)^margin b δ n :=
    (le_of_lt ((lt_add_one _).trans ht)).trans (pow_le_pow_right₀ hb' hn)
  rw [two_mul,pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ (b:ℝ)^margin b δ n))
  rw [← nsmul_eq_mul, ← sum_const, mul_sum]
  refine sum_le_sum fun v hv => ?_
  have hv' := (mem_terms.mp hv).1
  have hl : v.length ≤ q := by simpa only [List.length_map] using hq _ hv'
  have ha : |amplitude S v| ≤ C := by simpa [coeff] using hbound v hl hv'
  rw [coeff,abs_mul]
  exact mul_le_mul (hp _ hv') ha (abs_nonneg _) (by positivity)

end PolySeam
end
