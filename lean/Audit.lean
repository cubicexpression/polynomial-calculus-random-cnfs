import ProofComplexity

-- Adversary
#print axioms ProofComplexity.support_collision_count
#print axioms ProofComplexity.enumerate_formula
#print axioms ProofComplexity.unsat_adversary
-- AllOutside
#print axioms ProofComplexity.Records.outside_card_le
#print axioms ProofComplexity.Records.lean_medium_all_outside
-- Assembly
#print axioms ProofComplexity.assemble_adversary
-- Autarky
#print axioms ProofComplexity.minimal_lean
#print axioms ProofComplexity.no_lean_no_refutation
-- Batches
#print axioms ProofComplexity.Records.card_batch
#print axioms ProofComplexity.Records.batch_subset
#print axioms ProofComplexity.Records.batch_end
#print axioms ProofComplexity.Records.batch_disjoint
#print axioms ProofComplexity.Records.batch_cover
#print axioms ProofComplexity.Records.mem_initial
#print axioms ProofComplexity.Records.mem_detailed
#print axioms ProofComplexity.Records.card_detailed
#print axioms ProofComplexity.Records.card_initial_choose
#print axioms ProofComplexity.Records.card_initial
-- Classify
#print axioms ProofComplexity.Records.Entry.lengths
#print axioms ProofComplexity.Records.Entry.trichotomy
#print axioms ProofComplexity.Records.Entry.classify
-- Clauses
#print axioms ProofComplexity.poly_degree
#print axioms ProofComplexity.poly_apply
#print axioms ProofComplexity.J_mono
#print axioms ProofComplexity.J_mul
#print axioms ProofComplexity.poly_mem
#print axioms ProofComplexity.sat_one
-- Closure
#print axioms ProofComplexity.Records.medium_of_cut
#print axioms ProofComplexity.Records.round13_of_cut
-- Conditioning
#print axioms ProofComplexity.choose_frac_le
#print axioms ProofComplexity.row_sum
#print axioms ProofComplexity.conditional_product
-- Connected
#print axioms ProofComplexity.connected_descent
-- Cube
#print axioms ProofComplexity.mono_apply
#print axioms ProofComplexity.mono_independent
#print axioms ProofComplexity.mono_span
#print axioms ProofComplexity.cubeBasis_apply
#print axioms ProofComplexity.ml_X
#print axioms ProofComplexity.bit_sq
-- Cut
#print axioms ProofComplexity.Cut.period_bounds
#print axioms ProofComplexity.Cut.thin
#print axioms ProofComplexity.Cut.windows_separated
#print axioms ProofComplexity.Cut.trimmed_bounds
#print axioms ProofComplexity.Cut.dyadic_gap
#print axioms ProofComplexity.Cut.distant
#print axioms ProofComplexity.Cut.near
#print axioms ProofComplexity.Cut.Valid.test_subset
#print axioms ProofComplexity.Cut.Valid.test_card
#print axioms ProofComplexity.Cut.Valid.mean
#print axioms ProofComplexity.Cut.Valid.conditional
#print axioms ProofComplexity.Cut.distant_mean
#print axioms ProofComplexity.Cut.near_mean
-- CycleWidth
#print axioms ProofComplexity.cycle_parameters
-- Degree
#print axioms ProofComplexity.bit_mono
#print axioms ProofComplexity.mono_mem
#print axioms ProofComplexity.bit_deg
#print axioms ProofComplexity.const_span
-- Difference
#print axioms ProofComplexity.free_mono
#print axioms ProofComplexity.free_poly
#print axioms ProofComplexity.FreeOf.mul
#print axioms ProofComplexity.diff_mul
#print axioms ProofComplexity.diff_mono
#print axioms ProofComplexity.diff_deg
-- Disconnected
#print axioms ProofComplexity.disconnected_count
#print axioms ProofComplexity.disconnected_descent
#print axioms ProofComplexity.local_descent
#print axioms ProofComplexity.incidence_of_occurrence
#print axioms ProofComplexity.padded_local_descent
-- Embed
#print axioms ProofComplexity.embedClause_width
#print axioms ProofComplexity.embedClause_support
#print axioms ProofComplexity.zeroExtras_apply
#print axioms ProofComplexity.zeroExtras_W
#print axioms ProofComplexity.embedded_hard
#print axioms ProofComplexity.embedded_unsat
#print axioms ProofComplexity.appendGuard_width
#print axioms ProofComplexity.appendGuard_projects
#print axioms ProofComplexity.appendGuard_sat
#print axioms ProofComplexity.embedded_guarded_failure
#print axioms ProofComplexity.embedded_padded_failure
-- Endpoints
#print axioms ProofComplexity.Records.Description.endpoint_prod
#print axioms ProofComplexity.Records.Description.endpoint_cost
-- Entropy
#print axioms ProofComplexity.LogWidth.tends
#print axioms ProofComplexity.LogWidth.witnessLimit_le
#print axioms ProofComplexity.entropyE_le
#print axioms ProofComplexity.batch_identity
#print axioms ProofComplexity.batch_cost
#print axioms ProofComplexity.retirement_sum
#print axioms ProofComplexity.batch_factor
#print axioms ProofComplexity.batch_overhead
#print axioms ProofComplexity.EntropyCover.bound
#print axioms ProofComplexity.rare_of_cover
#print axioms ProofComplexity.round13_of_cover
-- FarBound
#print axioms ProofComplexity.Records.Entry.Valid.far_bound
-- FarCode
#print axioms ProofComplexity.Records.Entry.books_card
#print axioms ProofComplexity.Records.Entry.Far.encode
-- FarCount
#print axioms ProofComplexity.Records.Entry.card_spaced
#print axioms ProofComplexity.Records.Entry.mem_plans
#print axioms ProofComplexity.Records.Entry.plans_card
-- FarEvent
-- FarMarks
#print axioms ProofComplexity.Records.Entry.far_marks
#print axioms ProofComplexity.Records.Entry.Far.geometry
-- FarSaving
#print axioms ProofComplexity.Cut.Valid.hits_le
#print axioms ProofComplexity.Cut.Valid.far_saving
-- FirstLayer
#print axioms ProofComplexity.initial_overhead
#print axioms ProofComplexity.first_layer
-- Flag
#print axioms ProofComplexity.monRank_injective
#print axioms ProofComplexity.monRank_lt_degree
#print axioms ProofComplexity.flag_mono
#print axioms ProofComplexity.flag_zero
#print axioms ProofComplexity.flag_deg
#print axioms ProofComplexity.mem_flag
#print axioms ProofComplexity.flag_step
-- Fresh
#print axioms ProofComplexity.Cut.thin_fresh
#print axioms ProofComplexity.Cut.Fresh.conditional
#print axioms ProofComplexity.Cut.mem_changes
#print axioms ProofComplexity.Cut.payload_count
#print axioms ProofComplexity.Cut.fresh_family
-- FreshBound
#print axioms ProofComplexity.Records.Entry.Valid.fresh_bound
-- FreshEncode
#print axioms ProofComplexity.Records.FreshList.event_card
#print axioms ProofComplexity.Records.FreshList.event_cover
#print axioms ProofComplexity.Records.FreshList.thin_cuts
-- Guard
#print axioms ProofComplexity.strip_guards
#print axioms ProofComplexity.guards_sat
#print axioms ProofComplexity.guarded_failure_of_static
#print axioms ProofComplexity.guarded_failure
-- GuardCycle
#print axioms ProofComplexity.cyclic_guard
-- GuardFamily
#print axioms ProofComplexity.guarded_family
-- GuardWidth
#print axioms ProofComplexity.guard_width_bounds
#print axioms ProofComplexity.guard_log_width
#print axioms ProofComplexity.guard_base_likely
#print axioms ProofComplexity.guard_parameters
-- Hall
#print axioms ProofComplexity.sat_of_hall
#print axioms ProofComplexity.not_witness_empty
#print axioms ProofComplexity.minimal_deficiency
-- Heavy
#print axioms ProofComplexity.heavy_variable
-- Incidence
#print axioms ProofComplexity.count_cover
#print axioms ProofComplexity.signs_le
#print axioms ProofComplexity.incidence_draw_count
#print axioms ProofComplexity.count_selected
#print axioms ProofComplexity.count_many
#print axioms ProofComplexity.incidence_failure_count
#print axioms ProofComplexity.choose_exp_le
#print axioms ProofComplexity.incidence_prob_le
#print axioms ProofComplexity.incidence_prob_tendsto_zero
-- InitialCost
#print axioms ProofComplexity.Records.Description.price
#print axioms ProofComplexity.Records.Description.weighted
-- Iteration
#print axioms ProofComplexity.Iteration.charges
#print axioms ProofComplexity.Iteration.Steps.weights
#print axioms ProofComplexity.Iteration.Steps.mass_bound
#print axioms ProofComplexity.Iteration.Steps.test_bound
#print axioms ProofComplexity.Iteration.Steps.cover
#print axioms ProofComplexity.cover_of_iteration
#print axioms ProofComplexity.round13_of_iteration
-- Latest
#print axioms ProofComplexity.Records.Entry.saved_nonneg
#print axioms ProofComplexity.Records.Entry.Valid.rows
#print axioms ProofComplexity.Records.Entry.Valid.mass
#print axioms ProofComplexity.Records.Entry.Valid.children
-- Law
#print axioms ProofComplexity.prob_eq
#print axioms ProofComplexity.prob_nonneg
#print axioms ProofComplexity.prob_mono
#print axioms ProofComplexity.prob_union
#print axioms ProofComplexity.prob_compl
-- Lifting
#print axioms ProofComplexity.semantic_lifting
-- LocalDescent
#print axioms ProofComplexity.collision_count
#print axioms ProofComplexity.collision_prob_le
#print axioms ProofComplexity.collision_prob_tendsto_zero
#print axioms ProofComplexity.indexed_cap_iff
#print axioms ProofComplexity.indexed_failure_tendsto_zero
#print axioms ProofComplexity.descent_rounding
#print axioms ProofComplexity.local_descent_whp
-- LocalHall
#print axioms ProofComplexity.hall_prob_le
#print axioms ProofComplexity.hall_prob_tendsto_zero
-- LocalLemma
#print axioms ProofComplexity.asymmetric_lll
#print axioms ProofComplexity.residual_test
-- Matching
#print axioms ProofComplexity.Matches.empty
#print axioms ProofComplexity.Matches.sat
#print axioms ProofComplexity.Matches.active
#print axioms ProofComplexity.Matches.union
#print axioms ProofComplexity.Matches.insert
#print axioms ProofComplexity.augment_or_freeze
#print axioms ProofComplexity.local_rematch
#print axioms ProofComplexity.switch_bounds
-- Moment
#print axioms ProofComplexity.hit_moment
#print axioms ProofComplexity.rowSamples_card
#print axioms ProofComplexity.conditional_hits
-- Near
#print axioms ProofComplexity.Records.Entry.near_mark
#print axioms ProofComplexity.Records.Entry.Valid.near_bound
-- Order
#print axioms ProofComplexity.order_step
-- PC
#print axioms ProofComplexity.PC.degree
#print axioms ProofComplexity.PC.add
#print axioms ProofComplexity.PC.smul
#print axioms ProofComplexity.PC.prod_mul
#print axioms ProofComplexity.mem_sqSpan
#print axioms ProofComplexity.PC.mem_of_mul_closed
#print axioms ProofComplexity.PC.annihilated
#print axioms ProofComplexity.PC.no_refutation
-- Padding
#print axioms ProofComplexity.strip_padding
#print axioms ProofComplexity.padded_failure
-- Pair
#print axioms ProofComplexity.pair_reduction
#print axioms ProofComplexity.contained_no_refutation
-- Partition
#print axioms ProofComplexity.exists_minimal_witness
#print axioms ProofComplexity.no_medium_no_refutation
#print axioms ProofComplexity.partition_no_refutation
-- Points
#print axioms ProofComplexity.point_insert
#print axioms ProofComplexity.point_W
#print axioms ProofComplexity.full_W
-- Potential
#print axioms ProofComplexity.potential_bounds
#print axioms ProofComplexity.potential_mono
#print axioms ProofComplexity.potential_gain
#print axioms ProofComplexity.heavy_choice
-- Price
#print axioms ProofComplexity.rowSamples_price
#print axioms ProofComplexity.rowSamples_price_unrestricted
-- Projection
#print axioms ProofComplexity.projected_heavy
-- Quotient
#print axioms ProofComplexity.rep_mono
#print axioms ProofComplexity.ml_rep
#print axioms ProofComplexity.ml_surjective
#print axioms ProofComplexity.rep_ml_degree
#print axioms ProofComplexity.pc_sub_rep
#print axioms ProofComplexity.PC.multilinearize
#print axioms ProofComplexity.ml_ker
-- Records
#print axioms ProofComplexity.Records.pref_mono
#print axioms ProofComplexity.Records.pref_card
#print axioms ProofComplexity.Records.Ordered.exhausted
#print axioms ProofComplexity.Records.ordered_exists
#print axioms ProofComplexity.Records.batch_bounds
#print axioms ProofComplexity.Records.Ordered.allowance_card
#print axioms ProofComplexity.Records.Ordered.residual
#print axioms ProofComplexity.Records.Ordered.padding
#print axioms ProofComplexity.Records.Description.count_le
#print axioms ProofComplexity.Records.Description.matches
#print axioms ProofComplexity.Records.Description.sample
#print axioms ProofComplexity.Records.Description.endpoint_bounds
#print axioms ProofComplexity.Records.Description.padding_zero
#print axioms ProofComplexity.Records.lean_medium_records
-- Recovery
#print axioms ProofComplexity.Records.Description.recover_rows
#print axioms ProofComplexity.Records.Description.recover_vars
#print axioms ProofComplexity.Records.Description.recover_endpoint
-- Regime
#print axioms ProofComplexity.Records.eventual_regime
-- Remaining
#print axioms ProofComplexity.Records.band_bounds
#print axioms ProofComplexity.Records.Description.endpoint_window
#print axioms ProofComplexity.Records.Description.remaining_potential
#print axioms ProofComplexity.Records.Description.few_heavy
#print axioms ProofComplexity.Records.Description.remaining
-- Restart
#print axioms ProofComplexity.Records.Description.representatives
#print axioms ProofComplexity.Records.Description.restart
-- Restriction
#print axioms ProofComplexity.restrict_apply
#print axioms ProofComplexity.restrict_mono
#print axioms ProofComplexity.restrict_J
#print axioms ProofComplexity.restrict_flag
#print axioms ProofComplexity.restrict_coef
#print axioms ProofComplexity.restrict_pivot
-- Retire
#print axioms ProofComplexity.Records.block_card
#print axioms ProofComplexity.Records.cut_end
#print axioms ProofComplexity.Records.Description.mem_pref_iff
#print axioms ProofComplexity.Records.Description.mem_block_iff
#print axioms ProofComplexity.Records.Description.retire
#print axioms ProofComplexity.Records.two_pools
-- RetirePrice
#print axioms ProofComplexity.subset_price
#print axioms ProofComplexity.cover_price
#print axioms ProofComplexity.exception_sum_le
#print axioms ProofComplexity.retirement_price
#print axioms ProofComplexity.retirement_exceptions
-- RoundEight
#print axioms ProofComplexity.ordered_bound
#print axioms ProofComplexity.eight_medium
#print axioms ProofComplexity.ordered_transfer
#print axioms ProofComplexity.round_eight
-- RoundNine
#print axioms ProofComplexity.all_outside_bound
#print axioms ProofComplexity.nine_medium
#print axioms ProofComplexity.round_nine
-- RoundThirteen
#print axioms ProofComplexity.uniform_cut
#print axioms ProofComplexity.round_thirteen
-- RoundTwo
#print axioms ProofComplexity.round_two
-- Run
#print axioms ProofComplexity.Run.budget
#print axioms ProofComplexity.Run.invariants
#print axioms ProofComplexity.extend_run
-- Sampling
#print axioms ProofComplexity.card_support
#print axioms ProofComplexity.card_signs
#print axioms ProofComplexity.card_draw
#print axioms ProofComplexity.card_sample
#print axioms ProofComplexity.card_iid
#print axioms ProofComplexity.mem_formula
#print axioms ProofComplexity.formula_width
#print axioms ProofComplexity.satisfies_formula
#print axioms ProofComplexity.card_falsified
#print axioms ProofComplexity.card_satisfying
#print axioms ProofComplexity.sat_count_le
-- ScaleCharges
#print axioms ProofComplexity.ScaleBounds.retired
#print axioms ProofComplexity.ScaleBounds.initial
#print axioms ProofComplexity.ScaleBounds.previous
#print axioms ProofComplexity.ScaleBounds.price_one
#print axioms ProofComplexity.ScaleBounds.active
#print axioms ProofComplexity.ScaleBounds.charge
-- Scales
#print axioms ProofComplexity.alpha_bounds
#print axioms ProofComplexity.LogWidth.scales
#print axioms ProofComplexity.ordered_parameters
#print axioms ProofComplexity.ordered_saving
#print axioms ProofComplexity.eight_saving
-- SmallPool
#print axioms ProofComplexity.rowSamples_small_price
#print axioms ProofComplexity.choose_small_pool_price
-- Spectator
#print axioms ProofComplexity.diff_W
#print axioms ProofComplexity.mono_W
#print axioms ProofComplexity.mono_deg
#print axioms ProofComplexity.spectator_iff
#print axioms ProofComplexity.spectator_failure
-- Statements
#print axioms ProofComplexity.PC.weaken
#print axioms ProofComplexity.success_of_exclusions
#print axioms ProofComplexity.LogWidth.eventually_valid
#print axioms ProofComplexity.claim_le
#print axioms ProofComplexity.claim_transfer
-- Static
#print axioms ProofComplexity.W_row
#print axioms ProofComplexity.W_mono
#print axioms ProofComplexity.W_subset
#print axioms ProofComplexity.W_bit
#print axioms ProofComplexity.mono_mul_poly
#print axioms ProofComplexity.W_to_PC
#print axioms ProofComplexity.one_mem_W_to_PC
#print axioms ProofComplexity.static_transfer
-- Supply
#print axioms ProofComplexity.draw_supply
-- Transition
#print axioms ProofComplexity.Records.Entry.Valid.child
#print axioms ProofComplexity.Records.Entry.grouped.available
#print axioms ProofComplexity.Records.Entry.options_card
#print axioms ProofComplexity.Records.Entry.Valid.child_grouped
#print axioms ProofComplexity.Records.Entry.propagate
-- Tree
#print axioms ProofComplexity.Records.Regime.pos
#print axioms ProofComplexity.Records.Regime.bounds
#print axioms ProofComplexity.Records.Entry.Valid.split
#print axioms ProofComplexity.Records.Entry.Valid.tree
-- Triangular
#print axioms ProofComplexity.triangular
-- Twin
#print axioms ProofComplexity.twin_transfer
#print axioms ProofComplexity.twin_count
#print axioms ProofComplexity.twin_prob
-- TwinLimit
#print axioms ProofComplexity.twin_limit
-- Unsat
#print axioms ProofComplexity.sat_prob_le
#print axioms ProofComplexity.sat_prob_tendsto_zero
#print axioms ProofComplexity.unsat_prob_tendsto_one
-- UnsatFamily
#print axioms ProofComplexity.hard_supply
#print axioms ProofComplexity.unsat_family
