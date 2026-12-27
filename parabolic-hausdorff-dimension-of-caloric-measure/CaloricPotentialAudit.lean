module

public import Caloric.ActualHeatDecay
public import Caloric.ActualDyadicPotential
public import Caloric.ActualHeatSemigroup
public import Caloric.ActualFuturePotential
public import Caloric.ActualPotentialLossBound
public import Caloric.ActualPotentialGeometry
public import Caloric.ActualPotentialTail
public import Caloric.ActualPotentialContinuity
public import Caloric.ActualInteriorExhaustion
public import Caloric.ActualPotentialRealStep
public import Caloric.ActualCappedGridStop
public import Caloric.ActualGridPotentialStep
public import Caloric.ActualPotentialGridStop
public import Caloric.ActualPotentialStop
public import Caloric.ActualElapsedDomain
public import Caloric.ActualPotentialContactZero
public import Caloric.ActualDensityCarrier
public import Caloric.ActualContactCarrier

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatConstant_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gaussianPolynomialConstant_ge_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gaussianPolynomial_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_scaled
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_polynomial_decay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_decay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.potentialRadius_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.potentialRadius_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.potentialRadius_succ
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.potentialRadius_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotentialAnnulus_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ball_diff_singleton_subset_dyadic
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.localPotential_dyadic_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_translate_lintegral_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.spatial_heat_square_completion
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_product_square
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_semigroup
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatExpectation_lintegral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_shifted_semigroup
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.futurePotential_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.futurePotential_slice_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.passedSource_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.futurePotential_transition
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.futurePotential_loss
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatTailConstant_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_small_spatial_tail
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.futurePotential_passed_source_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_continuousAt_off_origin
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatSourceKernel_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatSourceKernel_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatSourceKernel_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatSourceKernel_continuousAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatSourceKernel_decay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.restricted_all_center_growth
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatDecayConstant_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatSource_far_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatSource_local_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatSource_uniform_small_tail
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatSource_integrable_uniform
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotentialReal_ofReal
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotential_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.potentialBCF_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.innerDistanceDomain_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.innerDistanceDomain_subset
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_mono_domain
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedExitTime_coe
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedExitTime_le_horizon
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedExitTime_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.past_segment_positive_distance
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.interiorScale_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.interiorScale_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedExitTime_inner_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotential_real_loss
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotential_real_passed_source_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridIndex_le_cap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGrid_before_index
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridApprox_tendsto_capped
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gridTime_add_step
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gridStep_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gridStep_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gridStep_cubic_total
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gridStep_cubic_total_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.grid_telescope
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.trajectory_origin_forward
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.preExitEvent_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.preExitEvent_actual_past
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.preExitEvent_distance
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotential_preExit_step
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.potentialPath_variable_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.potentialPath_time_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotential_inner_capped_stop
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotential_capped_stop
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotential_zero_after
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotential_stop_exit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.elapsed_unelapsed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.unelapsed_elapsed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.unelapsedCoordinate_isometry
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualElapsedDomain_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualElapsedDomain_origin
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualElapsedDomain_compl_nonempty
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.unelapsed_trajectory_origin
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.elapsed_actual_exitTime
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.elapsedExitMeasure_origin
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.elapsedExitMeasure_origin_identity
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPotential_contact_identity
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_survivingHeat_contact_zero_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.measure_ball_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.boundedDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.infiniteDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.infiniteDensity_witness
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exists_badDensity_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.enlarged_ball_ediam_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.infiniteDensity_hausdorff_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.infiniteDensity_dim_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.boundedDensity_real
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positive_compact_density_carrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.survivingHeatReal_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_compact_zero
