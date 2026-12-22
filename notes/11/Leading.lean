module
public import Lower
public import Bounds
public import Choice

@[expose] public section

/-! # Lower bound with a prescribed leading monomial -/

open Filter Topology Finset
open Seam (scale choose_scale)
noncomputable section
namespace PowerSeam

private theorem uniform_coeff (S : Finset ℕ) (P : DataSet) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n ∈ S, ∀ h : ℕ, |coeff P n h| ≤ (B:ℝ) := by
  choose b hb using fun n : ℕ => exists_nat_ge ((P (n-1)).bound : ℝ)
  refine ⟨S.sup b + 1, by omega, fun n hn h => ?_⟩
  have hle : b n ≤ S.sup b := Finset.le_sup hn
  have hreal : |coeff P n h| ≤ ((P (n-1)).bound : ℝ) := by
    unfold coeff
    exact_mod_cast (P (n-1)).bounded h
  exact hreal.trans ((hb n).trans (Nat.cast_le.mpr (hle.trans (Nat.le_succ _))))

private theorem transfer {q f M n : ℕ} (hq : q ≤ 10^n)
    (hf : f ≤ M * n) (hn : 0 < n) {a b : ℝ}
    (hb : 1 / (2 * (q : ℝ) * 10^f) ≤ |b|) (hq0 : 0 < q)
    (he : |a - b| ≤ 1 / (10 : ℝ)^((M+2)*n)) :
    1 / (10:ℝ)^((M+2)*n) ≤ |a| := by
  have hd : 4 * (q:ℝ) * 10^f ≤ (10:ℝ)^((M+2)*n) := by
    calc
      _ ≤ (10:ℝ)^n * 10^n * 10^(M*n) := by
        have h₁ : (4:ℝ) ≤ 10^n := by
          exact le_trans (by norm_num : (4:ℝ) ≤ 10^1) (pow_le_pow_right₀ (by norm_num) hn)
        have h₂ : (q:ℝ) ≤ 10^n := by exact_mod_cast hq
        gcongr; norm_num
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
  have h : 2 * (1 / (10 : ℝ)^((M+2)*n)) ≤ |b| := by
    apply le_trans _ hb
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith [abs_sub_abs_le_abs_sub b a, abs_sub_comm a b]

theorem leading_estimate (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n)
    (s : Finset (ℕ → ℕ)) (supp : Supported S s) (t : ℕ → ℕ)
    (ht : t ∈ s) (hord : ∀ r ∈ s, DescLex S r t) :
    ∃ K : ℕ, ∀ (H : ℕ) (p : (ℕ → ℕ) → ℤ),
      (∀ r ∈ s, (p r).natAbs ≤ 10^H) → 0 < p t * (-1:ℤ)^degree S t →
      1 / (10:ℝ)^(K * (H+1)) ≤ |poly S s p digits| := by
  let P : DataSet := fun m => Classical.choice (data_exists m)
  let c := 2*(S.sup id + 1)
  have hc : ∀ n ∈ S, 2*(n+1) ≤ c := by
    intro n hn
    have : n ≤ S.sup id := Finset.le_sup (f := id) hn
    unfold c
    omega
  obtain ⟨B,hB,hb⟩ := uniform_coeff S P
  let d := s.sup (degree S)
  have hd : ∀ r ∈ s, degree S r ≤ d := fun _ hr => Finset.le_sup hr
  obtain ⟨δ,hδ,hδ1,hsep⟩ := clearance S hs s t hord c B d
  obtain ⟨M, htgt⟩ := target_bound S hs t
  have herr := uniform_small S s P c (fun n hn => by have := hc n hn; omega) (M+2)
  have hcost := cost_small s.card c B d 1 (by norm_num)
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (hsep.and (htgt.and (herr.and (hcost.and (eventually_ge_atTop (S.sup t + 1))))))
  obtain ⟨J, hJ⟩ := choose_scale δ hδ L
  refine ⟨(M+2)*J, ?_⟩
  intro H p hp hp'
  obtain ⟨N,hn,hH,hu⟩ := hJ H
  obtain ⟨hw, hf, he, hcostN, hN⟩ := hL N hn
  have hscale : H ≤ scale N := by
    exact_mod_cast hH.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ1)
  have hq : rowDen c N ^ d ≤ 10^(scale N) := by
    apply (den_log c N d).trans
    rw [one_mul] at hcostN
    have : cost s.card c B d N < scale N := by exact_mod_cast hcostN
    exact Nat.pow_le_pow_right (by decide) (by unfold cost at this; omega)
  have hl := partial_lower S s supp P p t ht hp' c B N d H hc hB hb hN hd hp (hw H hH)
  have he' := he p fun r hr => (hp r hr).trans (Nat.pow_le_pow_right (by decide) hscale)
  have hsn : 0 < scale N := Nat.mul_pos (by omega : 0 < N) (by positivity)
  refine le_trans ?_ (transfer hq hf hsn hl (pow_pos (common_pos _ _) _) he')
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hu

end PowerSeam
end

#print axioms PowerSeam.leading_estimate
