module

public import Caloric.ActualJWConformalHarmonic
public import Caloric.ActualJWInversionBalls
public import Caloric.ActualJWConformalComparison
public import Caloric.ActualJWContentCarrier
public import Caloric.ActualJWFirstHitPartition
public import Caloric.ActualJWFiniteContentPooling
public import Caloric.ActualJWGlobalRate
public import Caloric.ActualJWStoppingToContent
public import Caloric.ActualJWGlobalAssembly
public import Caloric.ActualJWInversionGeometry
public import Caloric.ActualJWInversionDimension
public import Caloric.ActualJWInfinityChartLaw
public import Caloric.ActualJWInfinityPerron
public import Caloric.ActualJWInfinityPooling
public import Caloric.ActualJWInfinitySupport

@[expose] public section


/-! Direct named audit of actual JW global and inversion chart receivers. -/
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_harmonicAt_comp_analytic
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertAround_analyticAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertBack_analyticAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_inverted_harmonicAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_uninverted_harmonicAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvBallDen_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvBallRadius_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvBall_squared_identity
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvBall_mem_ball_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvBall_mem_closedBall_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvBall_mem_sphere_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvBall_center_norm
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvBall_avoids_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_inverse_ball_comparison
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_inverse_ball_comparison_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_inverse_upper_local
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_content_choose_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_content_small_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_JW_carrier_of_small_content
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_JW_dim_one_of_small_content
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.harmonicMeasure_frontier_null_actual
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.harmonicExit_subset_first_hit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.harmonicMeasure_subset_first_hit_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.harmonicMeasure_finite_partition_loss
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_content_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_content_finite_union_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_pool_dominated_classes
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_JW_pool_closed_boundary
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwMesh_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwMesh_lt_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwMesh_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwLogMesh_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwLogMesh_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwMesh_power_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwMesh_logratio_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_global_parameters
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_stopping_output_content
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_JW_small_content_from_realized_steps
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_JW_dim_one_from_realized_stages
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertBack_around
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertAround_back
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertAround_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertBack_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertedExterior_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertedCompact_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertedExterior_image_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertedCompact_bounded
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertedCompact_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertedCompact_has_inner_ball
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChart_original
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChart_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChart_bounded
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertBack_lipschitzOn
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertBack_dimH_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInvertAround_preimage_eq_image
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_inversion_pullback_full_carrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.harmonicExit_translate_time
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.harmonicExit_translate_point
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.harmonicMeasure_translate_actual
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwComplexExit_translate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChartLaw_original
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_original_carrier_of_infinity
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwComplexExit_frontier_full
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_complexPerronUpper_frontier_congr
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityPWB_resolutive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityPWB_representation_unique
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwOriginalInfinityPWB_resolutive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_complex_inv_image_eq_preimage
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChart_compl_inverse_image
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jw_inverse_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChart_open_of_avoids_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwComplexExit_subset_first_hit_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChartLaw_subset_first_hit_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChartLaw_boundary_full
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_JW_pool_infinity_closed_classes
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChart_open_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChart_bounded_of_inner_ball
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChartLaw_probability
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChart_boundary_image_subset
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.jwInfinityChartLaw_supported
