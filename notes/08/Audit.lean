import Jose
open Jose

-- The explicit subtype removes the abbreviation Step. This test uses the
-- actual power series rather than the name generating.
example (B : ℕ) (hB : 2 ≤ B) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : {p : ℕ // 2 ≤ p} × ℕ =>
        ((iteratedDeriv i.2 (fun z : ℝ => ∑' n : ℕ, (J i.1.val n : ℝ) * z ^ n)
          (1/(B:ℝ)) : ℝ) : ℂ)) :=
  josephus_independent B hB

example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun p : {k : ℕ // 2 ≤ k} =>
      ((∑' n, (J p.val n : ℝ) * (if n = 0 then 0 else (1/2)^n) : ℝ) : ℂ)) :=
  means_independent

#print axioms Jose.josephus_independent
#print axioms Jose.josephus_with_liouville
#print axioms Jose.means_independent
#print axioms Jose.josephus_bound
#print axioms Jose.ratio_bound
#print axioms Jose.universal

example (B : ℕ) (hB : 2 ≤ B) (y : ℝ) (hy : Liouville y) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option ({p : ℕ // 2 ≤ p} × ℕ) =>
        ((Option.elim i y (fun j =>
          iteratedDeriv j.2 (fun z : ℝ => ∑' n : ℕ, (J j.1.val n : ℝ) * z ^ n)
            (1/(B:ℝ))) : ℝ) : ℂ)) :=
  josephus_with_liouville B hB y hy
#print axioms Jose.josephus_transfer
#print axioms Jose.iteratedDeriv_fallingMoment
#print axioms Jose.sum_backward
#print axioms Jose.degree_sub
#print axioms Jose.chain_sub
#print axioms Jose.summable_eval_geo
#print axioms Jose.clear_weights
#print axioms Jose.Ratios.no_clash
#print axioms Jose.Ratios.clash_unique
#print axioms Jose.cost
#print axioms Jose.extend
#print axioms Jose.sparse_of_ratios
#print axioms Jose.finite_gap
#print axioms Jose.indep_of_bound
#print axioms Jose.indep_liouville
#print axioms Jose.iterate_marks
#print axioms Jose.joint_bound
#print axioms Jose.joint_independent
#print axioms Jose.joint_with_liouville
#print axioms Jose.finite_limit
#print axioms Jose.josephus_weights
#print axioms Jose.mass_nonneg
#print axioms Jose.mass_mul_le
#print axioms Jose.mass_bound
#print axioms Jose.coin_nonneg
#print axioms Jose.coin_hasSum
#print axioms Jose.coin_normalized
#print axioms Jose.coin_summable
#print axioms Jose.mean_summable
#print axioms Jose.mean_eq
#print axioms Jose.indep_complex
#print axioms Jose.integer_bound
#print axioms Jose.finite_ratio_bound
#print axioms Jose.J_zero
#print axioms Jose.J_one
#print axioms Jose.J_succ
#print axioms Jose.J_lt
#print axioms Jose.J_le
#print axioms Jose.jump_bound
#print axioms Jose.u_zero
#print axioms Jose.u_strictMono
#print axioms Jose.u_jump
#print axioms Jose.u_ge
#print axioms Jose.mem_u_iff
#print axioms Jose.J_diff
#print axioms Jose.u_error
#print axioms Jose.u_ratio
#print axioms Jose.direction_zero
#print axioms Jose.coeff_direction
#print axioms Jose.direction_degree_le
#print axioms Jose.direction_step
#print axioms Jose.ratios_independent
#print axioms Jose.rich_of_ratios
#print axioms Jose.Ratios.power_of_limit
#print axioms Jose.Ratios.eq_of_limit_one
#print axioms Jose.Ratios.ratio_near
#print axioms Jose.Ratios.near_index_atTop
#print axioms Jose.shiftRatio
#print axioms Jose.bound_scale
#print axioms Jose.bound_of_finite
#print axioms Jose.Protected.down
#print axioms Jose.degree_witness
#print axioms Jose.uniform_witness
#print axioms Jose.next_exists
