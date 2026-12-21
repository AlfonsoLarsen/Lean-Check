import F

/-! Companion verification for the English article.
Run from the root of a built clone with lake env lean ../article/CheckArticle.lean.
No new proof assumptions are introduced. The first example fixes exactly
the base index of Theorem 1, with an independent number field in each row. -/

open Filter Topology
example (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (K : {d : ℕ // 2 ≤ d} → Subfield ℂ) [∀ d, NumberField (K d)]
    (σ : ∀ d, ℕ → K d) (hnz : ∀ d h, σ d h ≠ 0)
    (hs : ∀ d, Tendsto (fun h => Real.log (Fred.size (σ d h)) / (d.val : ℝ)^h)
      atTop (𝓝 0)) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun d : {d : ℕ // 2 ≤ d} => ∑' h, (σ d h : ℂ) * α ^ (d.val ^ h)) :=
  Fred.independent_many_fields (ι := {d : ℕ // 2 ≤ d}) (α := α)
    (d := Subtype.val) ha ha0 ha1 K σ
    (fun d => d.property) Subtype.val_injective hnz hs

#check Algebra.natDenominator_dvd_iff
#check IsAlgebraic.natDenominator_ne_zero
#check NumberField.logHeight₁_eq
#check NumberField.totalWeight_eq_finrank
#check SeamAI.many_basis
#check SeamAI.many_parameters
#check SeamAI.many_reduce
#check SeamAI.JetSpan.aux
#check SeamAI.many_field
#check SeamAI.baseSet_small
#check SeamAI.subK
#check SeamAI.FreeSet
#check Seam.S
#check Seam.scale
#check Fred.kempner
#print Fred.size
#print Fred.Pick
#print Fred.measure
#print Fred.mass
#print Fred.value
#print Fred.Cover.v
#print Fred.Cover.bare

#check Fred.Z_back_poly
#print axioms Fred.Z_back_poly
#check Fred.coeff_loss
#print axioms Fred.coeff_loss
#check Fred.bridge
#print axioms Fred.bridge
#check Fred.amplify
#print axioms Fred.amplify
#check Fred.root_integral
#print axioms Fred.root_integral
#check Fred.compress
#print axioms Fred.compress
#check Fred.construct
#print axioms Fred.construct
#check Fred.coeff_stable
#print axioms Fred.coeff_stable
#check Fred.original_summable
#print axioms Fred.original_summable
#check Fred.Cover.bounds
#print axioms Fred.Cover.bounds
#check Fred.Cover.weight_bounds
#print axioms Fred.Cover.weight_bounds
#check Fred.Cover.base_lower
#print axioms Fred.Cover.base_lower
#check Fred.Cover.distinct
#print axioms Fred.Cover.distinct
#check Fred.Cover.powIndex_pos
#print axioms Fred.Cover.powIndex_pos
#check Fred.Cover.ratio
#print axioms Fred.Cover.ratio
#check Fred.Cover.increasing
#print axioms Fred.Cover.increasing
#check Fred.Cover.ratio_limit
#print axioms Fred.Cover.ratio_limit
#check Fred.Cover.summable_pick
#print axioms Fred.Cover.summable_pick
#check Fred.Cover.split_pick
#print axioms Fred.Cover.split_pick
#check Fred.Cover.weighted_term
#print axioms Fred.Cover.weighted_term
#check Fred.Cover.summable_S
#print axioms Fred.Cover.summable_S
#check Fred.Cover.non_normalized
#print axioms Fred.Cover.non_normalized
#check Fred.Cover.relation
#print axioms Fred.Cover.relation
#check Fred.Cover.dependent
#print axioms Fred.Cover.dependent
#check Fred.Cover.v_pos
#print axioms Fred.Cover.v_pos
#check Fred.Cover.v_increasing
#print axioms Fred.Cover.v_increasing
#check Fred.Cover.v_asymptotic
#print axioms Fred.Cover.v_asymptotic
#check Fred.Cover.v_ratio_limit
#print axioms Fred.Cover.v_ratio_limit
#check Fred.Cover.summable_bare
#print axioms Fred.Cover.summable_bare
#check Fred.Cover.bare_eq
#print axioms Fred.Cover.bare_eq
#check Fred.Cover.bare_relation
#print axioms Fred.Cover.bare_relation
#check Fred.Cover.bare_dependent
#print axioms Fred.Cover.bare_dependent
#check Fred.Cyclo.bounded
#print axioms Fred.Cyclo.bounded
#check Fred.cyclo_angle
#print axioms Fred.cyclo_angle
#check Fred.cyclo_between
#print axioms Fred.cyclo_between
#check Fred.cyclo_counterexample
#print axioms Fred.cyclo_counterexample
#check Fred.cyclo_gap
#print axioms Fred.cyclo_gap
#check Fred.cyclo_degrees
#print axioms Fred.cyclo_degrees
#check Fred.cyclo_no_fixed_field
#print axioms Fred.cyclo_no_fixed_field
#check Fred.unbounded_counterexample
#print axioms Fred.unbounded_counterexample
#check Fred.fixed_degree
#print axioms Fred.fixed_degree
#check Fred.descend
#print axioms Fred.descend
#check Fred.descendVar
#print axioms Fred.descendVar
#check Fred.square_height
#print axioms Fred.square_height
#check Fred.square_coeff
#print axioms Fred.square_coeff
#check Fred.square_non_mahler
#print axioms Fred.square_non_mahler
#check Fred.telescope_two
#print axioms Fred.telescope_two
#check Fred.telescope_height
#print axioms Fred.telescope_height
#check Fred.telescope_sharp
#print axioms Fred.telescope_sharp
#check Fred.square_algebraic
#print axioms Fred.square_algebraic
#check Fred.square_half
#print axioms Fred.square_half
#check Fred.extract
#print axioms Fred.extract
#check Fred.one_le_size
#print axioms Fred.one_le_size
#check Fred.size_le_iff
#print axioms Fred.size_le_iff
#check Fred.height_bound
#print axioms Fred.height_bound
#check Fred.height_size
#print axioms Fred.height_size
#check Fred.log_size_le_height
#print axioms Fred.log_size_le_height
#check Fred.height_limit
#print axioms Fred.height_limit
#check Fred.size_limit
#print axioms Fred.size_limit
#check Fred.size_limit_iff
#print axioms Fred.size_limit_iff
#check Fred.descend_scaled
#print axioms Fred.descend_scaled
#check Fred.jump
#print axioms Fred.jump
#check Fred.descentScaledVar
#print axioms Fred.descentScaledVar
#check Fred.jumpVar
#print axioms Fred.jumpVar
#check Fred.kempner_mixed
#print axioms Fred.kempner_mixed
#check Fred.kempner_square
#print axioms Fred.kempner_square
#check Fred.final_scaled
#print axioms Fred.final_scaled
#check Fred.pick
#print axioms Fred.pick
#check Fred.finite_independence
#print axioms Fred.finite_independence
#check Fred.fredholm_measure
#print axioms Fred.fredholm_measure
#check Fred.fredholm_fixed_degree
#print axioms Fred.fredholm_fixed_degree
#check Fred.fredholm_independent
#print axioms Fred.fredholm_independent
#check Fred.nishioka
#print axioms Fred.nishioka
#check Fred.independent_many_fields
#print axioms Fred.independent_many_fields
#check Fred.fixed_degree_many_fields
#print axioms Fred.fixed_degree_many_fields
#check Fred.move
#print axioms Fred.move
#check Fred.height_embedding
#print axioms Fred.height_embedding
#check Fred.nishioka_original
#print axioms Fred.nishioka_original
#check Fred.phase
#print axioms Fred.phase
#check Fred.pick_of_split
#print axioms Fred.pick_of_split
#check Fred.project
#print axioms Fred.project
#check Fred.shift_weighted
#print axioms Fred.shift_weighted
#check Fred.shift_series
#print axioms Fred.shift_series
#check Fred.shifted_weighted_independent
#print axioms Fred.shifted_weighted_independent
#check Fred.shifted_independent
#print axioms Fred.shifted_independent
#check Fred.shifted_weighted_measure
#print axioms Fred.shifted_weighted_measure
#check Fred.splitting
#print axioms Fred.splitting
#check Fred.sync_two
#print axioms Fred.sync_two
#check Fred.sync
#print axioms Fred.sync
#check Fred.sync_intervals
#print axioms Fred.sync_intervals
#check Fred.sync_window
#print axioms Fred.sync_window
#check Fred.pref_step
#print axioms Fred.pref_step
#check Fred.pref_coe
#print axioms Fred.pref_coe
#check Fred.pref_budget
#print axioms Fred.pref_budget
#check Fred.term_bound
#print axioms Fred.term_bound
#check Fred.series_summable
#print axioms Fred.series_summable
#check Fred.pref_limit
#print axioms Fred.pref_limit
#check Fred.pref_tail
#print axioms Fred.pref_tail
#check Fred.one_le_mass
#print axioms Fred.one_le_mass
#check Fred.height_le_mass
#print axioms Fred.height_le_mass
#check Fred.failure
#print axioms Fred.failure
#check Fred.all_windows
#print axioms Fred.all_windows
#check Fred.Z_step
#print axioms Fred.Z_step
#check Fred.window_coefficient
#print axioms Fred.window_coefficient
#check Fred.ratio_back
#print axioms Fred.ratio_back
#check Fred.ratio_fwd
#print axioms Fred.ratio_fwd
#check Fred.Z_back_step
#print axioms Fred.Z_back_step
#check Fred.Z_fwd_step
#print axioms Fred.Z_fwd_step
#check Fred.window_budget
#print axioms Fred.window_budget
#check Fred.Z_mem
#print axioms Fred.Z_mem
#check Fred.Z_back_mem
#print axioms Fred.Z_back_mem
