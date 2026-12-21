module
public import F.Cover

/-!
At α = 1/2, the weights of the covering system can be encoded in single
exponent shifts. Thus even with all coefficients equal to one, distinct
integer limits of consecutive ratios do not suffice.
-/

@[expose] public section

open Filter Topology

namespace Fred.Cover

def v (i : Index) (k : ℕ) : ℕ :=
  powIndex i k + if weight i k = 1 then 1 else 0

theorem v_pos (i : Index) (k : ℕ) : 0 < v i k :=
  lt_of_lt_of_le (powIndex_pos i k) (Nat.le_add_right _ _)

theorem v_increasing (i : Index) : StrictMono (v i) := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases i with
  | some i =>
    simpa only [v, weight, ite_true, add_lt_add_iff_right] using
      (increasing (some i)) k.lt_succ_self
  | none =>
    cases k with
    | zero => decide
    | succ k =>
      have h : 1 < powIndex none (k+1) :=
        (increasing none) (Nat.succ_pos k)
      have hd : base none = 2 := rfl
      unfold v
      rw [ratio none (k+1),hd]
      split_ifs <;> omega

theorem v_asymptotic (i : Index) :
    Tendsto (fun k => (v i k : ℝ) / powIndex i k) atTop (𝓝 1) := by
  have hp : Tendsto (fun k => (powIndex i k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (increasing i).tendsto_atTop
  have htop : Tendsto (fun k => 1 + (powIndex i k : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, add_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop ?_ ?_
  · intro k
    have hk : (0:ℝ) < powIndex i k := by exact_mod_cast powIndex_pos i k
    exact (one_le_div hk).2 (by exact_mod_cast Nat.le_add_right (powIndex i k) _)
  · intro k
    have hk : (0:ℝ) < powIndex i k := by exact_mod_cast powIndex_pos i k
    have hv : (v i k : ℝ) ≤ powIndex i k + 1 := by
      exact_mod_cast (show v i k ≤ powIndex i k + 1 by unfold v; split <;> omega)
    exact (div_le_iff₀ hk).2 (by simpa [add_mul, hk.ne'] using hv)

theorem v_ratio_limit (i : Index) :
    Tendsto (fun k => (v i (k+1) : ℝ) / v i k) atTop (𝓝 (base i : ℝ)) := by
  have h := (((v_asymptotic i).comp (tendsto_add_atTop_nat 1)).mul
    (ratio_limit i)).div (v_asymptotic i) one_ne_zero
  rw [one_mul, div_one] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have h1 : (powIndex i (k+1) : ℝ) ≠ 0 := by exact_mod_cast (powIndex_pos i _).ne'
  have h2 : (powIndex i k : ℝ) ≠ 0 := by exact_mod_cast (powIndex_pos i _).ne'
  have h3 : (v i k : ℝ) ≠ 0 := by exact_mod_cast (v_pos i _).ne'
  simp only [Function.comp_apply, Pi.div_apply]
  field_simp

noncomputable def bare (i : Index) : ℂ := ∑' k, (1/2 : ℂ) ^ v i k

theorem summable_bare (i : Index) : Summable (fun k => (1/2 : ℂ) ^ v i k) :=
  (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℂ)‖ < 1)).comp_injective
    (v_increasing i).injective

theorem bare_eq (i : Index) : bare i = (1/2 : ℂ) * S (1/2) i := by
  rw [bare,S,← tsum_mul_left]
  apply tsum_congr
  intro k
  have hw : weight i k = 1 ∨ weight i k = 2 := by
    have := weight_bounds i k
    omega
  rcases hw with h | h <;> simp [v,h,pow_succ]
  ring

theorem bare_relation : bare none = ∑ i, bare (some i) := by
  simp only [bare_eq, relation (by norm_num : ‖(1/2 : ℂ)‖ < 1), Finset.mul_sum]

theorem bare_dependent : ¬ AlgebraicIndependent (algebraicClosure ℚ ℂ) bare := by
  intro ha
  let c : Index → algebraicClosure ℚ ℂ := fun i => Option.elim i (-1) (fun _ => 1)
  have hc : ∑ i, c i • bare i = 0 := by
    rw [Fintype.sum_option]
    simp [c,bare_relation]
  have h0 := Fintype.linearIndependent_iff.mp ha.linearIndependent c hc none
  simp [c] at h0

#print axioms v_pos
#print axioms v_increasing
#print axioms v_ratio_limit
#print axioms summable_bare
#print axioms bare_relation
#print axioms bare_dependent

end Fred.Cover
