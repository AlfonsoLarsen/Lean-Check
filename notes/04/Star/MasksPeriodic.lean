module

public import Star.MasksControls

/-! Periodic profiles with bounded integral deviations. The jumps inside a
block can have rational limits different from the ratio between blocks.
The coefficient selected for the argument is the full coefficient of the
block, after adding phases of equal weight. -/

@[expose] public section
open Filter Topology Polynomial
namespace SeamStar
noncomputable section
open Seam

theorem maskCoeff_polynomial (P : Polynomial ℂ) (d : ℕ) :
    maskCoeff P 1 d = P.coeff d := by
  have hi (k i : ℕ) : (maskRemainder P 1 k).coeff i = P.coeff (i+k) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [maskRemainder]
      simp only [mul_one, coeff_divX, coeff_sub, coeff_C, Nat.succ_ne_zero,
        ite_false, sub_zero, ih]
      congr 1
      omega
  simpa only [Nat.zero_add, maskCoeff, coeff_zero_eq_eval_zero] using hi d 0

/-- Regrouping absolutely convergent series into successive finite blocks. -/
theorem mask_regroup {f g : ℕ → ℂ} (hf : Summable f) (hg : Summable g)
    {p : ℕ} (hp : 0 < p) (h : ∀ k, g k = ∑ i ∈ Finset.range p, f (p*k+i)) :
    (∑' n, f n) = ∑' k, g k := by
  have he (k) : (∑ n ∈ Finset.range (p*k), f n) = ∑ i ∈ Finset.range k, g i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, h]
  have ht : Tendsto (fun k => p*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hp) tendsto_id
  have h' := hf.tendsto_sum_tsum_nat.comp ht
  simp only [Function.comp_def, he] at h'
  exact tendsto_nhds_unique h' hg.tendsto_sum_tsum_nat

def blockP (p : ℕ) (m : ℕ → ℕ) (d : ℕ → ℕ → ℤ) (c : ℕ → ℂ) (α : ℂ) (k : ℕ) :
    Polynomial ℂ :=
  ∑ i ∈ Finset.range p, C (c (p*k+i) * α ^ d k i) * X ^ m i

theorem blockP_coeff (p : ℕ) (m : ℕ → ℕ) (d : ℕ → ℕ → ℤ)
    (c : ℕ → ℂ) (α : ℂ) (k n : ℕ) :
    (blockP p m d c α k).coeff n =
      ∑ i ∈ Finset.range p, if n = m i then c (p*k+i) * α ^ d k i else 0 := by
  unfold blockP
  generalize Finset.range p = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, coeff_add, ih, coeff_C_mul, coeff_X_pow]
    split <;> simp

theorem blockP_finite (p : ℕ) (m : ℕ → ℕ) (d : ℕ → ℕ → ℤ)
    (hd : ∀ i < p, (Set.range fun k => d k i).Finite)
    (c : ℕ → ℂ) (hc : (Set.range c).Finite) (α : ℂ) :
    (Set.range (blockP p m d c α)).Finite := by
  have hi (t : Finset ℕ) (ht : t ⊆ Finset.range p) :
      (Set.range (fun k => ∑ i ∈ t, C (c (p*k+i) * α ^ d k i) * X ^ m i)).Finite := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (Set.finite_range_const (α := ℕ) (c := (0 : Polynomial ℂ)))
    | @insert i t hi ih =>
      have hd' := hd i (Finset.mem_range.mp (ht (Finset.mem_insert_self _ _)))
      have hh := ih (Finset.Subset.trans (Finset.subset_insert _ _) ht)
      apply ((hc.image2 (fun z j => C (z * α ^ j) * X ^ m i) hd').image2
        (fun x y => x+y) hh).subset
      rintro _ ⟨k,rfl⟩
      simp only [Finset.sum_insert hi]
      exact Set.mem_image2.mpr ⟨_,Set.mem_image2.mpr
        ⟨_,Set.mem_range_self (p*k+i),_,Set.mem_range_self k,rfl⟩,_,Set.mem_range_self k,rfl⟩
  exact hi _ (Finset.Subset.refl _)

theorem blockP_eval (p : ℕ) (m v u : ℕ → ℕ) (d : ℕ → ℕ → ℤ)
    (he : ∀ k, ∀ i < p, (u (p*k+i) : ℤ) = ↑(v k * m i) + d k i)
    (c : ℕ → ℂ) (α : ℂ) (ha0 : α ≠ 0) (k : ℕ) :
    (blockP p m d c α k).eval (α ^ v k) = ∑ i ∈ Finset.range p, c (p*k+i) * α ^ u (p*k+i) := by
  rw [blockP, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_mul, eval_C, eval_pow, eval_X, ← pow_mul, ← zpow_natCast α (u (p*k+i)),
    he k i (Finset.mem_range.mp hi), zpow_add₀ ha0, zpow_natCast]
  ring

theorem blockP_algebraic (p : ℕ) (m : ℕ → ℕ) (d : ℕ → ℕ → ℤ)
    (c : ℕ → ℂ) (hc : ∀ n, IsAlgebraic ℚ (c n))
    (α : ℂ) (ha : IsAlgebraic ℚ α) (k n : ℕ) :
    IsAlgebraic ℚ ((blockP p m d c α k).coeff n) := by
  rw [blockP_coeff]
  have hp (j : ℤ) : IsAlgebraic ℚ (α ^ j) := by
    cases j with
    | ofNat j => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact ha.pow j
    | negSucc j => rw [zpow_negSucc]; exact (ha.pow _).inv
  apply IsIntegral.isAlgebraic
  apply IsIntegral.sum _ _
  intro i _
  split
  · exact ((hc _).mul (hp _)).isIntegral
  · exact isAlgebraic_zero.isIntegral


/-- A rational period profile u[p*k+i] = m[i] * v[k] + d[k,i], with
bounded integer deviations in each phase, permits finite-alphabet algebraic
weights c. The block ratio tends to a/b. A single nonvanishing degree t
divisible by neither a nor b gives transcendence. -/
theorem periodic_weighted_powers
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (p : ℕ) (hp : 0 < p)
    (u : ℕ → ℕ) (hu : StrictMono u)
    (v : ℕ → ℕ) (hv : StrictMono v) (hv0 : ∀ k, 0 < v k)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (v (k+1) : ℝ) / v k) atTop (𝓝 ((a:ℝ) / b)))
    (m : ℕ → ℕ) (hm : ∀ i < p, 0 < m i)
    (d : ℕ → ℕ → ℤ) (hd : ∀ i < p, (Set.range fun k => d k i).Finite)
    (he : ∀ k, ∀ i < p, (u (p*k+i) : ℤ) = ↑(v k * m i) + d k i)
    (c : ℕ → ℂ) (hc : (Set.range c).Finite) (hca : ∀ n, IsAlgebraic ℚ (c n))
    {t : ℕ} (ha' : ¬ a ∣ t) (hb' : ¬ b ∣ t)
    (hfreq : ∃ᶠ k in atTop,
       (∑ i ∈ Finset.range p, if t = m i then c (p*k+i) * α ^ d k i else 0) ≠ 0) :
    Transcendental ℚ (∑' n, c n * α ^ u n) := by
  let R := blockP p m d c α
  let I := Set.range R
  let _ : Finite I := blockP_finite p m d hd c hc α
  let σ := Set.rangeFactorization R
  let P : I → Polynomial ℂ := fun z => z.val
  let Q : I → Polynomial ℂ := fun _ => 1
  have hP (z : I) (n : ℕ) : IsAlgebraic ℚ ((P z).coeff n) := by
    obtain ⟨k,hk⟩ := z.property
    unfold P
    rw [← hk]
    exact blockP_algebraic p m d c hca α ha k n
  have hQ (z : I) (n : ℕ) : IsAlgebraic ℚ ((Q z).coeff n) := by
    unfold Q
    rw [coeff_one]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  have hP0 (z : I) : (P z).eval 0 = 0 := by
    obtain ⟨k,hk⟩ := z.property
    unfold P
    rw [← hk, ← coeff_zero_eq_eval_zero]
    unfold R
    rw [blockP_coeff]
    exact Finset.sum_eq_zero fun i hi => ite_eq_right (hm i (Finset.mem_range.mp hi)).ne
  have hQ0 (z : I) : (Q z).eval 0 = 1 := eval_one
  have hw : ∃ᶠ k in atTop, maskCoeff (P (σ k)) (Q (σ k)) t ≠ 0 := by
    refine hfreq.mono fun k hk => ?_
    change maskCoeff (blockP p m d c α k) 1 t ≠ 0
    rwa [maskCoeff_polynomial, blockP_coeff]
  have hmain := masks_of_degree P Q hP hQ hP0 hQ0 α ha ha0 ha1 v hv hv0 σ
    hab hb hcop hlim ha' hb' hw
  have hg := masks_summable P Q hP hQ hP0 hQ0 α ha ha1 v hv σ
  obtain ⟨C,hC⟩ := (hc.image (fun x => ‖x‖)).bddAbove
  have hf : Summable (fun n => c n * α ^ u n) := by
    apply Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (norm_nonneg _) ha1).comp_injective hu.injective).mul_left C)
    intro k
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC (Set.mem_image_of_mem _ (Set.mem_range_self k)))
      (pow_nonneg (norm_nonneg _) _)
  rw [mask_regroup hf hg hp (fun k => ?_)]
  · exact hmain
  · change (blockP p m d c α k).eval (α ^ v k) / (1 : Polynomial ℂ).eval (α ^ v k) = _
    rw [eval_one, div_one]
    exact blockP_eval p m v u d he c α ha0 k

/-- Fixed shifts give a periodic profile with successive limits
1,...,1,r. The required sum is the combined coefficient of the entire block. -/
theorem periodic_fixed_shifts
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (p : ℕ) (hp : 0 < p)
    (u : ℕ → ℕ) (hu : StrictMono u)
    (v : ℕ → ℕ) (hv : StrictMono v) (hv0 : ∀ k, 0 < v k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (v (k+1) : ℝ) / v k) atTop (𝓝 (r:ℝ)))
    (d : ℕ → ℕ) (he : ∀ k, ∀ i < p, u (p*k+i) = v k + d i)
    (hnz : (∑ i ∈ Finset.range p, α ^ d i) ≠ 0) :
    Transcendental ℚ (∑' n, α ^ u n) := by
  obtain ⟨a,b,hab,hb,hc,heq⟩ := fixed_ratio_parts r hr hn
  rw [← heq] at hlim
  have hh (k : ℕ) (i : ℕ) (hi : i < p) : (u (p*k+i) : ℤ) = ↑(v k * 1) + ↑(d i) := by
    rw [he k i hi, mul_one, Nat.cast_add]
  have hA : ¬ a ∣ 1 := fun h => by have := Nat.le_of_dvd Nat.one_pos h; omega
  have hB : ¬ b ∣ 1 := fun h => by have := Nat.le_of_dvd Nat.one_pos h; omega
  have h := periodic_weighted_powers α ha ha0 ha1 p hp u hu v hv hv0 hab hb hc hlim
    (fun _ => 1) (fun _ _ => Nat.one_pos) (fun _ i => (d i : ℤ))
    (fun _ _ => Set.finite_range_const) hh
    (fun _ => 1) Set.finite_range_const (fun _ => isAlgebraic_one) hA hB
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => by simpa using hnz))
  simpa only [one_mul] using h

end
end SeamStar
