module
public import Jose.BoundDef

@[expose] public section

/-! # Transferring the polynomial bound to unscaled coordinates and infinite families -/

namespace Jose
open MvPolynomial

variable {σ : Type}

/-- Scaling each coordinate by a fixed nonzero integer preserves a fixed-support
polynomial lower bound in the reverse direction. -/
theorem bound_scale (x : σ → ℝ) (r : σ → ℤ) (hr : ∀ j, r j ≠ 0)
    (h : Bound (fun j => (r j : ℝ) * x j)) : Bound x := by
  classical
  intro F
  let d : (σ →₀ ℕ) → ℤ := fun t => t.prod fun j k => (r j)^k
  let D : ℤ := ∏ t ∈ F, d t
  let m : (σ →₀ ℕ) → ℤ := fun t => ∏ v ∈ F.erase t, d v
  have hd (t : σ →₀ ℕ) : d t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hr j)
  have hm (t : σ →₀ ℕ) : m t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => hd v
  have hmd (t) (ht : t ∈ F) : m t * d t = D := Finset.prod_erase_mul F d ht
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt |(D:ℝ)| (by norm_num : 1 < (2:ℝ))
  obtain ⟨K,hK⟩ := h F
  refine ⟨K * (C+1) + C, ?_⟩
  intro H P hsub hcoeff hP
  let Q : MvPolynomial σ ℤ := ∑ t ∈ F, monomial t (P.coeff t * m t)
  have hq (t : σ →₀ ℕ) : Q.coeff t = if t ∈ F then P.coeff t * m t else 0 := by
    simp [Q, coeff_monomial]
  have hqs : Q.support ⊆ F := by
    intro t ht
    by_contra hn
    exact mem_support_iff.mp ht (by simp [hq, hn])
  have hqn : Q ≠ 0 := by
    intro he
    apply hP
    ext t
    by_cases ht : t ∈ F
    · have hb := hq t
      rw [he, AddMonoidAlgebra.coeff_zero, zero_apply, ite_eq_left ht] at hb
      exact (mul_eq_zero.mp hb.symm).resolve_right (hm t)
    · rw [AddMonoidAlgebra.coeff_zero, zero_apply]
      by_contra hne
      exact ht (hsub (mem_support_iff.mpr hne))
  have hqc (t : σ →₀ ℕ) : |(Q.coeff t : ℝ)| ≤ 2^(H+C) := by
    rw [hq]
    split
    · next ht =>
      have hd1 : (1:ℝ) ≤ |(d t : ℝ)| := by exact_mod_cast Int.one_le_abs (hd t)
      have hm1 : |(m t : ℝ)| ≤ 2^C := by
        calc
          _ ≤ |(m t : ℝ)| * |(d t : ℝ)| := le_mul_of_one_le_right (abs_nonneg _) hd1
          _ = |(D:ℝ)| := by rw [← abs_mul, ← Int.cast_mul, hmd t ht]
          _ ≤ _ := hC.le
      rw [Int.cast_mul, abs_mul, pow_add]
      exact mul_le_mul (hcoeff t) hm1 (abs_nonneg _) (by positivity)
    · simp only [Int.cast_zero, abs_zero]
      positivity
  have hb := hK (H+C) Q hqs hqc hqn
  have he : aeval (fun j => (r j : ℝ) * x j) Q = (D:ℝ) * aeval x P := by
    have hPF : P = ∑ t ∈ F, monomial t (P.coeff t) := by
      refine P.as_sum.trans (Finset.sum_subset hsub ?_)
      intro t _ ht
      have hc : P.coeff t = 0 := by simpa only [mem_support_iff, not_not] using ht
      rw [hc, map_zero]
    unfold Q
    conv_rhs => rw [hPF, map_sum, Finset.mul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have he' : (d t : ℝ) = t.prod (fun j k => (r j : ℝ)^k) := by
      simp [d, Finsupp.prod]
    simp only [aeval_monomial, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_mul,
      mul_pow, Finsupp.prod_mul, ← he']
    rw [← hmd t ht, Int.cast_mul]
    ring
  rw [he, abs_mul] at hb
  have hbound : 1 / (2:ℝ)^(K*(H+C+1)) ≤ 2^C * |aeval x P| :=
    hb.trans (mul_le_mul_of_nonneg_right hC.le (abs_nonneg _))
  have hpow : K * (H+C+1) + C ≤ (K*(C+1)+C)*(H+1) := by
    nlinarith [Nat.zero_le (K*C*H), Nat.zero_le (C*H)]
  apply le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hpow))
  rw [pow_add, div_mul_eq_div_div]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm _ ((2:ℝ)^C)])

/-- A finite collection of monomials uses a finite set of variables, chosen
before the coefficient height is specified. -/
theorem bound_of_finite (x : σ → ℝ)
    (h : ∀ s : Finset σ, Bound (fun i : s => x i)) : Bound x := by
  classical
  intro F
  let s := F.biUnion Finsupp.support
  let f : s → σ := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  let G := F.preimage (Finsupp.mapDomain f)
    (Finsupp.mapDomain_injective hf).injOn
  obtain ⟨K,hK⟩ := h s G
  refine ⟨K, ?_⟩
  intro H P hsub hc hp
  have hs : (P.vars : Set σ) ⊆ Set.range f := by
    intro i hi
    obtain ⟨d, hd, hi⟩ := (mem_vars_iff_mem_support i).mp hi
    exact ⟨⟨i, Finset.mem_biUnion.mpr ⟨d, hsub hd, hi⟩⟩, rfl⟩
  obtain ⟨Q,rfl⟩ := exists_rename_eq_of_vars_subset_range P f hf hs
  have hq : Q.support ⊆ G := by
    intro t ht
    apply Finset.mem_preimage.mpr
    exact hsub (mem_support_iff.mpr (by rw [coeff_rename_mapDomain _ hf]; exact mem_support_iff.mp ht))
  have hqc (t) : |(Q.coeff t : ℝ)| ≤ 2 ^ H := by
    rw [← coeff_rename_mapDomain f hf Q t]
    exact hc _
  have hne : Q ≠ 0 := by
    intro hz
    apply hp
    rw [hz, map_zero]
  rw [aeval_rename]
  exact hK H Q hq hqc hne

end Jose
