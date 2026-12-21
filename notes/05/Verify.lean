import Star

#check Seam.seam_rational_function
#print axioms Seam.seam_rational_function
#check Seam.binary_signs
#print axioms Seam.binary_signs
#check Seam.lambert_noninteger_ratio
#print axioms Seam.lambert_noninteger_ratio
#check Seam.lambert_plus_noninteger_ratio
#print axioms Seam.lambert_plus_noninteger_ratio
#check Seam.fibonacci_noninteger_ratio
#print axioms Seam.fibonacci_noninteger_ratio
#check Seam.pell_noninteger_ratio
#print axioms Seam.pell_noninteger_ratio
#check Seam.lucas_noninteger_ratio
#print axioms Seam.lucas_noninteger_ratio
#check Seam.core_proof
#print axioms Seam.core_proof
#check Seam.no_relation
#print axioms Seam.no_relation
#check Seam.uniform_return
#print axioms Seam.uniform_return
#check Seam.isolate
#print axioms Seam.isolate
#check Seam.offgrid_aux
#print axioms Seam.offgrid_aux
#check Seam.barrier
#print axioms Seam.barrier
#check Seam.series_summable
#print axioms Seam.series_summable
#check Seam.seam_summable
#print axioms Seam.seam_summable
#print Seam.SignStatement

-- Additional checks for all named public proof lemmas in this project.
#print axioms Seam.norm_le_exp_height
#print axioms Seam.prefix_budget_of_bound
#print axioms Seam.prefix_budget
#print axioms Seam.prefix_budget_sign
#print axioms Seam.aux_budget
#print axioms Seam.frequent_class
#print axioms Seam.choose_window
#print axioms Seam.early_weight
#print axioms Seam.choose_sign_window
#print axioms Seam.controls_real
#print axioms Seam.controls_denominator
#print axioms Seam.controls_kernel
#print axioms Seam.controls_lambert
#print axioms Seam.controls_lambert_minus
#print axioms Seam.controls_lambert_plus
#print axioms Seam.pell_binet
#print axioms Seam.lucas_binet
#print axioms Seam.controls_sqrt_alg
#print axioms Seam.controls_golden_alg
#print axioms Seam.fibonacci_law
#print axioms Seam.lucas_law
#print axioms Seam.pell_law
#print axioms Seam.BinaryLaw.reciprocal
#print axioms Seam.BinaryLaw.sign_at
#print axioms Seam.BinaryLaw.transfer
#print axioms Seam.controls_binary
#print axioms Seam.controls_prefix
#print axioms Seam.controls_binary_parity
#print axioms Seam.controls_fibonacci_parity
#print axioms Seam.controls_pell_parity
#print axioms Seam.controls_lucas_parity
#print axioms Seam.controls_fibonacci
#print axioms Seam.controls_pell
#print axioms Seam.controls_lucas
#print axioms Seam.controls_sign_of_core
#print axioms Seam.fixed_data_field
#print axioms Seam.fixed_ratio_parts
#print axioms Seam.fixed_impossible
#print axioms Seam.fixed_of_core
#print axioms Seam.coeff_by_weight
#print axioms Seam.select_frame
#print axioms Seam.shifted_coeffs
#print axioms Seam.cluster_ne
#print axioms Seam.defect_bound
#print axioms Seam.repeat_of_determinism
#print axioms Seam.no_repeat_defects
#print axioms Seam.jumps_false
#print axioms Seam.jump_reach
#print axioms Seam.jump_intersect
#print axioms Seam.jump_step_bound
#print axioms Seam.neg_log_norm_le_height
#print axioms Seam.rectangle
#print axioms Seam.scaled_rem
#print axioms Seam.relation_jumps
#print axioms Seam.relation_determinism
#print axioms Seam.val_pow
#print axioms Seam.norm_pos_alpha
#print axioms Seam.scale_ne
#print axioms Seam.scale_S
#print axioms Seam.scale_tiny
#print axioms Seam.R_le_S
#print axioms Seam.shift_R
#print axioms Seam.factor_R
#print axioms Seam.initial_ne_zero
#print axioms Seam.initial_shift'
#print axioms Seam.seriesCoeff_zero
#print axioms Seam.seriesCoeff_nonzero
#print axioms Seam.seriesRemainder_step
#print axioms Seam.seriesRemainder_eval
#print axioms Seam.series_quotient_bounded
#print axioms Seam.series_no_poles
#print axioms Seam.seriesCoeff_bound
#print axioms Seam.taylor_bounds
#print axioms Seam.series_term_bound
#print axioms Seam.geometric_tail_bound
#print axioms Seam.tail_bound
#print axioms Seam.signDenom_eval
#print axioms Seam.signDenom_zero
#print axioms Seam.signCoeff_zero
#print axioms Seam.signCoeff_one
#print axioms Seam.signCoeff_finite
#print axioms Seam.signCoeff_bound
#print axioms Seam.sign_taylor
#print axioms Seam.sign_term_bound
#print axioms Seam.sign_summable
#print axioms Seam.sign_tail
#print axioms Seam.mk_eq
#print axioms Seam.rep
#print axioms Seam.const_bound
#print axioms Seam.slow_const
#print axioms Seam.mem_S
#print axioms Seam.mem_R
#print axioms Seam.inv_R
#print axioms Seam.finite_R
#print axioms Seam.fixed_witness
#print axioms Seam.sign_witness
#print axioms Kepler.Fib.clear_finite
#print axioms Kepler.Fib.clear_eval
#print axioms Kepler.Fib.eval_composed
#print axioms Kepler.Fib.coeff_composed
#print axioms Kepler.Fib.jet_exists
#print axioms Kepler.Fib.jet_kernel
#print axioms Kepler.Fib.zero_of_dy_eq_zero
#print axioms Kepler.Fib.simple_jet
#print axioms Kepler.Fib.powRest_continuous
#print axioms Kepler.Fib.taylor_pow
#print axioms Kepler.Fib.eval_dy_eq
#print axioms Kepler.Fib.taylor_aux
#print axioms Kepler.Moving.nat_mem
#print axioms Kepler.Moving.restPow_mem
#print axioms Kepler.Moving.expand_pow
#print axioms Kepler.Moving.expand_aux
#print axioms Kepler.Moving.Scaled.weaken
#print axioms Kepler.Moving.Initial.scaled
#print axioms Kepler.Moving.Initial.add_higher
#print axioms Kepler.Moving.Initial.shift
#print axioms Kepler.Moving.Initial.ne_zero
#print axioms Kepler.Moving.eval_mem_subring
#print axioms Kepler.Moving.initial_poly
#print axioms Kepler.Moving.noncancel
#print axioms Kepler.Moving.shifted_power_mem
#print axioms Kepler.Moving.composed_mem
#print axioms Kepler.Moving.common_denominator
#print axioms Kepler.Moving.integral_jet
#print axioms Kepler.Moving.ratio_steps
#print axioms Kepler.Moving.quotient_ratio
#print axioms Kepler.Moving.offset_limit
#print axioms Kepler.Plan.masa_prefijo

-- Theorem A* and its applications.
#check Star.raw_escape
#check Star.certificate_escape
#check Star.transcendence_of_certificates
#check Star.affine_frequent
#check Star.product_masks
#check Star.nested_masks_frequent
#check Star.nested_square
#check Star.nested_quotient
#check Star.quotient_rational_sums
#check Star.mobius_obstruction
#check Star.profile_powers
#check Star.powers_phase_sum
#check Star.product_three_halves
#check Star.product_three_halves_from_two
#check Star.fibonacci_neighbors
#check Star.lucas_neighbors
#check Star.pell_neighbors
#check SeamStar.lambert_three_shifts
#check SeamStar.lambert_bounded_shifts
#check SeamStar.masks_linear
#check SeamStar.masks_of_class
#check SeamStar.masks_of_degree
#check SeamStar.periodic_weighted_powers
#check SeamStar.masks_fibonacci
#check SeamStar.masks_pell
#check SeamStar.masks_lucas
#check Star.millin_complete
#check Star.millin_union
#check SeamStar.dyadic_product
#check SeamStar.closedMask_value
#check SeamStar.closedIndex_ratio
#print Star.Raw
#print Star.Fits
#print Star.Fresh
#print Star.PowersProfileGoal
#print Star.NeighborGoal
#print Star.ProductGoal
#print axioms Star.affine_escape
#print axioms Star.product_core
#print axioms Star.poly_row
#print axioms Star.rat_grid
#print axioms Star.certificate_escape
#print axioms Star.transcendence_of_certificates
#print axioms SeamStar.closedIndex_two
#print axioms SeamStar.closedIndex_strict
#print axioms SeamStar.closedIndex_ratio
#print axioms SeamStar.closedMask_step
#print axioms SeamStar.closedMask_hasSum
#print axioms SeamStar.closedMask_value
#print axioms SeamStar.dyadic_finite
#print axioms SeamStar.dyadic_hasProd
#print axioms SeamStar.dyadic_product
#print axioms Star.product_three_halves
#print axioms Star.product_three_halves_from_two
#print axioms Star.product_plus
#print axioms Star.fibonacci_neighbors
#print axioms Star.pell_neighbors
#print axioms Star.lucas_neighbors
#print axioms Star.unit_lim
#print axioms Star.default_frame
#print axioms Star.atom_lim
#print axioms Star.atom_ne
#print axioms Star.profile_factor
#print axioms Star.escape
#print axioms Star.initial_mul
#print axioms Star.Approx.monomial
#print axioms Star.Approx.weight
#print axioms Star.Approx.const
#print axioms Star.Approx.one
#print axioms Star.Approx.zero
#print axioms Star.Approx.mem
#print axioms Star.Approx.add
#print axioms Star.Approx.neg
#print axioms Star.Approx.sub
#print axioms Star.Approx.mul
#print axioms Star.Approx.pow
#print axioms Star.Approx.shift
#print axioms Star.Approx.inv_one_add
#print axioms Star.Approx.inv_one_sub
#print axioms Star.Approx.finish
#print axioms Star.half_unit
#print axioms Star.growth_dichotomy
#print axioms Star.stable_scale
#print axioms Star.Approx.residue
#print axioms Star.Approx.inv
#print axioms Star.Approx.div
#print axioms Star.initial_mobius
#print axioms Star.Approx.mobius
#print axioms Star.Stable.unit
#print axioms Star.Open.add_left
#print axioms Star.Open.mul_left
#print axioms Star.Open.finish
#print axioms Star.Open.mem
#print axioms Star.Open.mobius
#print axioms SeamStar.masks_summable
#print axioms SeamStar.masks_of_witness
#print axioms SeamStar.masks_of_degree
#print axioms SeamStar.masks_linear
#print axioms SeamStar.mask_field
#print axioms SeamStar.mask_term
#print axioms SeamStar.mask_taylor
#print axioms SeamStar.mask_poly_budget
#print axioms SeamStar.mask_height
#print axioms SeamStar.mask_bounds
#print axioms SeamStar.maskClass_iff
#print axioms SeamStar.maskClass_sum
#print axioms SeamStar.maskWitness_of_class
#print axioms SeamStar.maskClass_projective
#print axioms SeamStar.masks_of_class
#print axioms SeamStar.masks_of_projective_class
#print axioms SeamStar.lambert_algebraic_shifts
#print axioms SeamStar.lambert_bounded_shifts
#print axioms SeamStar.lambert_three_shifts
#print axioms SeamStar.masks_binary_signs
#print axioms SeamStar.masks_fibonacci
#print axioms SeamStar.masks_pell
#print axioms SeamStar.masks_lucas
#print axioms SeamStar.maskCoeff_polynomial
#print axioms SeamStar.mask_regroup
#print axioms SeamStar.blockP_coeff
#print axioms SeamStar.blockP_finite
#print axioms SeamStar.blockP_eval
#print axioms SeamStar.blockP_algebraic
#print axioms SeamStar.periodic_weighted_powers
#print axioms SeamStar.periodic_fixed_shifts
#print axioms SeamStar.maskCoeff_one
#print axioms SeamStar.maskCoeff_map
#print axioms SeamStar.maskWitness_descent
#print axioms SeamStar.mask_singleton
#print axioms SeamStar.maskWitness_of_degree
#print axioms Star.millin_tail
#print axioms Star.millin_tail_phi
#print axioms Star.millin_one
#print axioms Star.millin_three
#print axioms Star.millin_complete
#print axioms Star.millin_union
#print axioms Star.mobius_escape
#print axioms Star.mobius_height
#print axioms Star.mobius_reverse
#print axioms Star.mobius_budget
#print axioms Star.mobius_obstruction
#print axioms Star.neighbor_signs
#print axioms Star.neighbor_binary
#print axioms Star.neighbor_fibonacci
#print axioms Star.neighbor_pell
#print axioms Star.neighbor_lucas
#print axioms Star.neighbor_initial_mul
#print axioms Star.neighbor_row
#print axioms Star.neighbor_prefix
#print axioms Star.neighbor_core
#print axioms Star.neighbor_gap
#print axioms Star.nsign_limit
#print axioms Star.neighbor_term_bound
#print axioms Star.neighbor_summable
#print axioms Star.neighbor_tail_limit
#print axioms Star.nsign_height
#print axioms Star.neighbor_height
#print axioms Star.nested_masks
#print axioms Star.nested_square
#print axioms Star.nested_pick
#print axioms Star.nested_unit
#print axioms Star.nested_core
#print axioms Star.nested_tail_error
#print axioms Star.nested_frequent_core
#print axioms Star.nested_masks_frequent
#print axioms Star.nested_summable
#print axioms Star.nested_quotient
#print axioms Star.nested_rec
#print axioms Star.nested_height
#print axioms Star.nested_before_limit
#print axioms Star.nested_bounded
#print axioms Star.nested_limit
#print axioms Star.fresh_periodic
#print axioms Star.profile_powers
#print axioms Star.product_multipliable
#print axioms Star.product_of_goal
#print axioms Star.product_budget
#print axioms Star.product_recurrence
#print axioms Star.product_data_error
#print axioms Star.product_data
#print axioms Star.product_floor_ratio
#print axioms Star.product_floor_mono
#print axioms Star.product_half_real_of_goal
#print axioms Star.product_floor_tail_of_goal
#print axioms Star.product_floor_of_goal
#print axioms Star.mask_lead_limit
#print axioms Star.mask_plus_limit
#print axioms Star.mask_grid
#print axioms Star.product_masks_impossible
#print axioms Star.product_masks
#print axioms Star.product_geometric_tail
#print axioms Star.product_gap
#print axioms Star.product_scaled_error
#print axioms Star.moving_lead
#print axioms Star.affine_frequent
#print axioms Star.powers_profile_core
#print axioms Star.fresh_of_unbounded
#print axioms Star.powers_profile_budget
#print axioms Star.powers_profile_limit
#print axioms Star.powers_profile_of_goal
#print axioms Star.mass_of_blocks
#print axioms Star.eventually_of_phases
#print axioms Star.uniform_of_phases
#print axioms Star.growth_of_phases
#print axioms Star.powers_phase_sum
#print axioms Star.quotient_rational_sums
#print axioms Star.quotient_moments
#print axioms Star.fitted_shift
#print axioms Star.raw_fits
#print axioms Star.raw_escape
#print axioms Star.row_data
#print axioms Star.geom_escape
#print axioms Star.first_next
#print axioms Star.initial_ratio
