module

public import Caloric.ActualParabolic
public import Caloric.ActualDimensions
public import Caloric.ActualFirstExit
public import Caloric.ActualBrownianRaw
public import Caloric.ActualBrownianTail
public import Caloric.ActualBrownianContinuity
public import Caloric.ActualWienerProduct
public import Caloric.ActualExitSupport
public import Caloric.ActualPastEvents
public import Caloric.ActualHeatKernel

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.timeValue_make
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.timeMake_value
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.continuous_timeValue
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.continuous_timeMake
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.time_dist
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.parabolic_dist
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.paraValue_make
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.paraMake_value
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.continuous_paraMake
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.continuous_paraValue
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sqrt_abs_lt_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.paraMake_preimage_ball
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.paraVolume_ball
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.timeReflect_involutive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.timeReflect_isometry
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.upperMeasureDim_le_carrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lowerMeasureDim_le_positive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.le_upperMeasureDim_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.le_lowerMeasureDim_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.upperDim_mono_absolutelyContinuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lowerDim_anti_absolutelyContinuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.upperDim_null_equiv
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lowerDim_null_equiv
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positive_smul_null_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.upperDim_positive_smul
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lowerDim_positive_smul
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.upperDim_restrict_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lowerDim_restrict_ge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lowerDim_of_AC_hausdorff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lowerDim_le_upperDim
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dimH_countable_carrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarPath_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarPath_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.wiener_zero_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.clockTime_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.continuous_clockTime
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.continuous_trajectory
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.continuous_trajectory_joint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.trajectory_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.hitTimes_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_of_nonempty
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_ne_top_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_isLeast
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_le_iff_hit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.closed_hit_by
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.finiteExitSet_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitPoint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.caloricMeasure_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.caloricMeasure_total
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.caloricMeasure_inside_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rawEval_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rawBrownian_preBrownian
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rawBrownian_increment_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rawBrownian_zero_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gaussian_exp_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gaussian_abs_tail_exp
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gaussian_abs_tail_power
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadMesh_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadThreshold_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadNode_succ
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadNode_adjacent_nndist
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadNode_nested
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadBad_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadBad_measureReal_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadLevelBad_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadLevelBad_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadGood_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadGood_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadApprox_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadThreshold_succ
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadThreshold_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadMesh_coe
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadIndex_le_block
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadIndex_nested_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadNode_error
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.adjacent_chain
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadGood_eventually_steps
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadApprox_step
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadApprox_tail
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadApprox_cauchy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadLimit_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadLimit_error
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadApprox_close
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.dyadLimit_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.regularRealPath_eval_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.regularRealPath_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.fixedTime_bad_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.fixedTime_ae_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.regularRealPath_modification
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.realWiener_brownian
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pathFromCoords_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarPath_pathFromCoords
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pathFromCoords_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarPath_wiener_map
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalar_wiener_brownian
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.wienerLaw_actual
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_pos_of_start_inside
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.trajectory_before_exit_mem
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitPoint_mem_frontier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.caloricMeasure_frontier_full
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_le_of_outside_at
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_le_time_width
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.caloricMeasure_probability_of_time_width
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.timeReflect_trajectory
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.reflection_hitTimes
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.reflection_exitTime
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.reflection_exitPoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.reflection_caloricMeasure
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.coordPast_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.past_eval_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.spatialPastFromCoord_path
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastTrajectory_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastTrajectory_path
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastHitEvent_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastHitEvent_iff_hit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.finite_exit_event_past_preimage
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_le_prefactor
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lintegral_fin_product
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gaussianProduct_withDensity
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_eq_product
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.freeCoords_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.freePosition_heatLaw
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_lintegral_one
