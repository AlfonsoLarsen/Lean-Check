module
public import Isolate
public import Uniform
public import Approx
public import Choice

@[expose] public section


/-! Transfer the finite-word estimate to the real numbers at a scale
proportional to the number of digits allowed in each coefficient. -/
open Filter Topology Finset
noncomputable section
namespace Seam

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

theorem leading_estimate (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ)
    (ht : t ∈ s) (hord : ∀ r ∈ s, Before r t) :
    ∃ K : ℕ, ∀ (H : ℕ) (p : ℕ × ℕ → ℤ),
      (∀ r ∈ s, (p r).natAbs ≤ 10^H) → 0 < p t * (-1:ℤ)^degree t →
      1 / (10:ℝ)^(K * (H+1)) ≤
        |∑ r ∈ s, (p r:ℝ) * (decimal 0 ^ r.1 * decimal 1 ^ r.2)| := by
  let d := s.sup degree
  have hd : ∀ r ∈ s, degree r ≤ d := fun _ hr => Finset.le_sup hr
  obtain ⟨δ,hδ,hδ1,hsep⟩ := clearance s t hord d
  obtain ⟨M, htgt⟩ := target_bound t
  have herr := uniform_small _ _ _ _ (approx 0 (by decide)) (approx 1 (by decide)) s (M+2)
  have hcost := cost_small s.card d 1 1 (by norm_num)
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (hsep.and (htgt.and (herr.and (hcost.and (eventually_ge_atTop (degree t + 1))))))
  obtain ⟨J, hJ⟩ := choose_scale δ hδ L
  refine ⟨(M+2)*J, ?_⟩
  intro H p hp hp'
  obtain ⟨N,hn,hH,hu⟩ := hJ H
  obtain ⟨hw, hf, he, hc, hN⟩ := hL N hn
  have hs : H ≤ scale N := by
    exact_mod_cast hH.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ1)
  have hq : rowDen N ^ d ≤ 10^(scale N) := by
    apply (den_log N d).trans
    rw [one_mul] at hc
    have : cost s.card d 1 N < scale N := by exact_mod_cast hc
    exact Nat.pow_le_pow_right (by decide) (by unfold cost at this; omega)
  have hl := partial_lower s p t ht hp' N d H hN hd hp (hw H hH)
  have he' := he p fun r hr => (hp r hr).trans (Nat.pow_le_pow_right (by decide) hs)
  have hsn : 0 < scale N := Nat.mul_pos (by omega : 0 < N) (by positivity)
  refine le_trans ?_ (transfer hq hf hsn hl (pow_pos (common_pos _) _) he')
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hu

end Seam
#print axioms Seam.leading_estimate
