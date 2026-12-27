module

public import R256

@[expose] public section
open MeasureTheory ProbabilityTheory R256 R256.Actual Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory
-- Expanded source-gauge, actual Gaussian product, and conditional path statements.
example (α b : ℝ) (hα : 0 ≤ α) (hα1 : α < 1) (hb : 0 < b) :
    ∃ N : ℕ, 0 < N ∧
    (1/2:ℝ≥0∞) ≤ (Measure.pi (fun _ : Fin N => gaussianReal 0 1))
      {x : Fin N → ℝ |
        ENNReal.ofReal (b * Real.sqrt (N:ℝ)) ≤
        ⨆ n : ℕ, ⨆ π : Fin (n+1)→ℕ,
          if StrictMono π then
            sInf {v | ∃ c : ℝ, 0<c ∧
              (∑ i : Fin n, ∫ t in (0:ℝ)..(
                ‖(gMeasure N 1)[gPartial N N|gFiltration N (π i.succ)] x -
                  (gMeasure N 1)[gPartial N N|gFiltration N (π i.castSucc)] x‖/c),
                2*t/(Real.log (Real.log (Real.exp (Real.exp 1)+1/t)))^α) ≤ 1 ∧
              v = ENNReal.ofReal c} else 0} := by
  exact actual_gaussian_orlicz_failure α b hα hα1 hb

example (r : ℝ) (hr : 2 < r) (hnear : Real.exp 16 + 201 ≤ 1/(r-2)) :
    let J := Nat.floor (1/(r-2))
    let N := 2^J
    (1/2:ℝ≥0∞) ≤ (Measure.pi (fun _ : Fin N=>gaussianReal 0 1))
      {x : Fin N→ℝ | ENNReal.ofReal (Real.sqrt (N:ℝ) * Real.sqrt
         (Real.log (2+1/(r-2)))/16) ≤
        ⨆ n : ℕ, ⨆ π : Fin (n+1)→ℕ, if StrictMono π then
          ENNReal.ofReal ((∑ i : Fin n,
             ‖(gMeasure N 1)[gPartial N N|gFiltration N (π i.succ)] x -
               (gMeasure N 1)[gPartial N N|gFiltration N (π i.castSucc)] x‖ ^ r)^(1/r))
          else 0} := by
  exact actual_gaussian_lower_growth r hr hnear

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.intervalLux_mono
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.psi_modular_nonstrict_of_intervalLux_lt
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.clamped_increment_split
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.intervalLux_subadditive
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.psi_all_scale
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_lintegral_small_set
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_short_intervalLux
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_accumulated_intervalLux_continuous
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.intervalLux_eq_rational
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.measurable_intervalLux_psi
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.firstCrossing_le_iff
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.firstCrossing_eq_level
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.isStoppingTime_firstCrossing
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_lux_crossing_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_lux_firstCrossing_isStoppingTime
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_goodLambda_integrated
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_goodLambda_moment
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.measurable_intervalLux_random
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.measurable_stopped_accumulatedLux
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_stoppedLux_goodLambda
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_stoppedLux_moment_from_conditional_windows
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.monotone_partition_remove_repetitions
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_mono
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_mono_modular
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_le_of_modular
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_subadditive
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_same
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.psi_one_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_adjacent_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_sum_blocks
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_path_bound
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseNext_le_sentinel
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseNext_gt_of_active
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseNext_sentinel_fixed
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseNext_le_iff
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseStop_le_sentinel
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseStop_succ_gt_of_active
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseStop_ge_index
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseStop_sentinel
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_zero_path
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparse_next_prebound
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_measurable_at
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseCrossing_measurable_at
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseNext_isStoppingTime
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseStop_isStoppingTime
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparseDomination_path
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_variationLux_eq_iSup_interval
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseActive_succ_subset
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseActive_antitone
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseGood_pairwiseDisjoint
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparse_random_conditional_budget
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparse_good_conditional_budget
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_doob_condExp_weak
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_congr_on
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_le_all
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_local_bin
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_local_weak
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_condExp_clm
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_hilbert_condExp_norm_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_condExp_norm_zero_future
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparseDomination_condExp
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparseGood_condExp
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_condExp_density_prod
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_convexOn_negative_rpow
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_negative_rpow_tangent
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_condExp_masked_negpow
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_condExp_masked_pos
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_negpow_half
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_condExp_half_of_budget
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_weighted_condExp_bdd
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_weighted_node
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualDoobMax_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualDoobMax_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualDoobMax_ge
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualDoobMax_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualDoobMax_trunc_weak
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_power_layercake
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_doob_strong_rpow
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_weighted_doob_holder
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_condExp_nonneg_pullout
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_node_pairing
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_weighted_family_pge2
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_positive_Lp_from_pairing
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sigma_negative_power_integrable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualSparseAveraging_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualSparseAveraging_nonneg_ae
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_nonneg_weighted_pair
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_weighted_norm_pge2_bounded
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_pairing_sum
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_pairing_symm
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_dual_power_weight
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_Ap_dual_receiver
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_weighted_norm_plt2_bounded
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_condExp_pos_mono_limit
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparseAveraging_mono_limit
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_ennreal_rpow_iSup_pos
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparseAveraging_moment_limit
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_relative_trunc_extend
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_weighted_norm_finite
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_positiveCondExp_finite_eq
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_dualWeight_finite_eq
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_Ap_finite_conditional
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_relative_weight_moment
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_nonneg_integrable_of_moment
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_weighted_norm_physical
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseLabelA_subset_active
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseLabelE_pairwiseDisjoint
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseLabelA_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseLabelE_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.sparseLabel_half_budget
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sparse_label_sum
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_weightedCritical_finite
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_weightedCritical_all_horizons
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_positiveCondExp_strict_pos
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_Ap_finite_means
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualWeightGate_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualWeightGate_mono
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualWeightGate_ae_cover
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_integrable_weight_on_gate
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_positiveCondExp_restrict
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_Ap_restrict_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualWeightGateIndex_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualWeightGateIndex_mem
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualWeightGateIndex_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.measurable_select_nat_value
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualLocalCondExp_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualLocalCondExp_agrees_gate
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_hilbert_integrable_of_weightMoment
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_weightedCritical_generalWeights
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_weightedR_generalWeights
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actualLocalCondExp_agrees_global
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_add_paths
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_translate
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_le_totalVariation
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGood_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGood_antitone
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyCross_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyCross_pairwiseDisjoint
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyCross_subset_bad
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyBad_weak
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyBad_real_measure
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyCross_jump_budget
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_inner_integrable_bdd
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_condExp_integral_inner_simple
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_condExp_integral_inner_bdd
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyDiff_integrable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyDiff_condExp_zero
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyClipped_integrable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyClipped_stronglyMeasurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyClipped_ae_bdd
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyComp_ae_bdd
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGoodInc_condExp_zero
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGoodInc_integrable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGoodInc_stronglyMeasurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGoodInc_ae_bdd
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyComp_eq_neg_cross
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyComp_L1_budget
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_sq_integrable_bdd
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyBoundedValue_stronglyMeasurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyBoundedValue_ae_bdd
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyClipped_energy_step
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyComp_corrected_energy
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_gundy_good_energy
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGoodPath_integrable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGoodPath_stronglyMeasurable
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGoodPath_ae_bdd
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGoodPath_energy_identity
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyGoodPath_condExp_terminal
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyPath_identity_good
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.gundyPath_variation_good
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_gundy_weak_finite
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_gundy_weak_all
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_weightedCritical_generalWeights_from_strong2
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_weightedR_generalWeights_from_strong2
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_cosh_sqrt_convex
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_hilbert_cosh_binary_one
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_hilbert_cosh_binary
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryAverage_const
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryAverage_congr
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryAverage_mono
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryProbability_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryProbability_le_one
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryProbability_congr
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryProbability_const
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryProbability_succ
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryEnergy_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryHits_iff
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryHitsProbability_of_hit
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryHitsProbability_zero
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryHitsProbability_succ_of_budget
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryHitsProbability_succ_over_budget
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_cosh_hitting
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_clock_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryStep_norm
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryWalk_translate
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryClockClip_nonpos
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryClockClip_before
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryClockClip_after
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryInterp_continuous
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryInterp_nonpos
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryInterp_before
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryInterp_after
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryInterp_endpoint
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryInterp_short_first_dist
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryInterp_prefix_approx
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryProbability_mono
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryWindowEvent_shift
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryWindowEvent_boundary_to_hit
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_window_tail_large
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_window_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryAverage_eq_sum
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryLeafMeasure_event
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_windowSq_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_unit_window_L2
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryWalk_append
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryEnergy_append
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryEnergy_take_mono
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryEnergy_take_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryPath_interp
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryPath_prefix
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryPath_suffix
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryVariation_empty
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryVariation_prefix_mono
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.discreteIntervalLux_shift_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryVariation_append_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryVariation_single_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryVariation_lt_top
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryVariation_le_continuous_unit
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryStep_smul
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryWalk_smul
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryEnergy_smul
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryPath_smul
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_discreteLux_smul_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryVariation_smul_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryWindowD_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryWindowD_eq
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_energy_variation_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryProbability_first_crossing
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryVariation_crossing_local
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_goodLambda_probability
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_goodLambda_distribution
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryAverage_add
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryAverage_const_add
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryLeafMeasure_singleton
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binaryAverage_lintegral
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryAverage_energy_identity
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_energy_lintegral
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryGoodDelta_pos
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryGoodDelta_le
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryGoodA_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryGoodA_small
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.binaryCriticalD_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json
#check R256.Actual.actual_binary_critical_strong2
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryNodeMean_terminal
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryNodeMean_children
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryNodeMean_step
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryWalk_mean
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryPath_mean
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryTerminalVariation_eq
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_binary_terminal_energy
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_binary_terminal_strong2
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryVectorAverage_congr
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryVectorAverage_add
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryVectorAverage_zero
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryVectorAverage_sum
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryVectorAverage_indicator
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryVectorAverage_real
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryVectorAverage_block
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryVectorAverage_decode
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.decodeBlocks_append
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.decodeBlocks_length
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.decodeBlocks_concat
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.kernelAverage_binary_blocks
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.kernelTerminalVariation_lt_top
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryTerminalVariation_lt_top
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.decodeBlocks_prefix
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.binaryNodeMean_block
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_discreteLux_subsequence_le
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.kernelVariation_binary_block_le
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_kernel_dyadic_strong2
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.finiteLuxReal_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.finiteLux_ne_top
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.finiteLuxReal_diff_one
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.finiteLuxReal_tendsto
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_integer_probability_counts
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_binary_decoder_counts
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_binary_kernel_approx
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.kernelAverage_tendsto
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.kernelNodeMean_tendsto
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.kernelTerminalVariation_tendsto
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_kernel_strong2
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_empty
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_child_subset
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_children_disjoint
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_children_union
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomMass_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomMass_children_sum
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomIntegral_children_sum
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomKernel_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomKernel_sum
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomMass_zero_measure
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomMean_mass
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomKernel_weighted_average_eq_integral
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomKernel_mean
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_prefix_partition
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_prefix_disjoint
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_prefix_eq_sum
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_prefix_integrable
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_prefix_integral
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_prefix_mass_pos_ae
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomKernel_integral_label
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomMean_sq_weight_le
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomMean_sq_integral_le
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_atom_strong2
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.simpleLabelPath_length
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.simpleLabelAt_value
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.simpleLabelAt_measurable_eq
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.simpleLabelAtom_eq_iInter
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.simpleLabelAtom_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.simpleLabelAt_constant_on_prefix
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_L2_lintegral
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_L2_square_integral
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_condExp_simple_L2_approx
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomMean_memLp
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomMean_sub
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtomMean_of_constant
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_atom_projection_error
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.finiteLuxReal_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.finiteLuxReal_le_total
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.finiteLuxReal_memLp
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.finiteLuxReal_diff_sq_integral
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_square_with_error
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_remove_two_error_parameters
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAtom_prefix_measurable
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_condExp_finite_simple_receiver
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_critical_strong2_finite_real
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_critical_strong2_all
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_critical_weak
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_r_weak
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_weighted_critical_integrable
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_weighted_r_integrable
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.positiveCondExp_congr_ae
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualAp_congr_ae
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_weight_representative
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualSparseFactor_power
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualCriticalStrongFactor_power
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_weighted_critical_ae
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_weighted_r_ae
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_critical_weakNorm
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_r_weakNorm
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.gaussianGrowthLowerC_pos
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_gaussian_growth_scaled_input
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_gaussian_growth_norm_lower
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualCriticalStrongFactor_finite
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actualR256Cp_eq
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_R256_input_LpNorm_eq
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_R256_endpoint_weighted
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_R256_growth_weighted
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_R256_L1_norm_eq
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_R256_endpoint_weak
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_R256_growth_weak
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_R256_complex_endpoint_weighted
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_R256_complex_growth_weighted
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_R256_complex_endpoint_weak
-- Auxiliary axiom audit in scripts/auxiliary.json

#check R256.Actual.actual_R256_complex_growth_weak
-- Auxiliary axiom audit in scripts/auxiliary.json
