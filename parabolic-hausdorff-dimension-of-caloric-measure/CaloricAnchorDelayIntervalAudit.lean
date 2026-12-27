module

public import Caloric.ActualJointExit
public import Caloric.ActualPointReturn
public import Caloric.ActualLaplaceDefect
public import Caloric.ActualAnchorDefectReturn
public import Caloric.ActualAnchorGaussianCost
public import Caloric.ActualAnchorTrial
public import Caloric.ActualAnchorLiteralDelay
public import Caloric.ActualIntervalMoments
public import Caloric.ActualIntervalStop
public import Caloric.ActualIntervalExitLaw
public import Caloric.ActualPairRayScalar
public import Caloric.ActualStaticRayBound

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.clockTime_joint_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_trajectory_all_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.joint_closed_hit_by
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_exitTime_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.deterministic_full_frame_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.clockTime_add
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_trajectory_restart
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_restart_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitTime_restart_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.spatialPath_neg_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.realPath_neg_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarPath_neg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.wienerLaw_neg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_wiener_neg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pointReturnDomain_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pointReturnDomain_compl_nonempty
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pointReturnTime_clock
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pointReturnTime_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pointReturnTime_at_anchor
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pointReturnTime_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ray_to_point_return
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pointReturnTime_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_point_return_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.laplaceDefect_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.laplaceDefect_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.laplaceDefect_le_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.laplaceDefect_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.laplaceDefect_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.laplaceDefect_subadd
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.laplaceDefect_le_elapsed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualDefect_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualExpectedDefect_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualExpectedDefect_mem_Icc
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_ray_defect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_point_return_defect_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_point_return_defect_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.anchorDefectSup_mem_Icc
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.anchorDefectSup_ge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.restartTimeState_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.restart_actualState
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.remainingDefect_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.remainingDefect_mem_Icc
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.remainingDefect_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_defect_from_anchor_sup
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_displacement_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_displacement_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_displacement_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_anchor_displacement_cost
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_anchor_one_trial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_anchor_sup_defect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_exitTime_domain_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualExpectedDefect_domain_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalar_space_one_dist
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_anchor_delay_of_fibers
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.compactAbsorbingTarget_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.compactAbsorbingTarget_contains_fiber
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_literal_anchor_delay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_literal_anchor_hit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_defect_ge_infinite_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_literal_anchor_finite_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_anchor_finite_list
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.intervalDomain_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.intervalDomain_compl_nonempty
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.interval_frontier_endpoints
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physical_coordinate_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physical_coordinate_map
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_coordinate_moment_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_coordinate_moment_two
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_coordinate_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_coordinate_sq_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.futureAtTime_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.futureAtTime_frame
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_strict_exit_future_test
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_strict_exit_first_moment
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_strict_exit_second_moment
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedIntervalTime_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedIntervalTime_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedIntervalPos_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedIntervalTime_on_exit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedIntervalTime_on_survive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedIntervalPos_range
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedIntervalTime_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedIntervalPos_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.cappedIntervalPos_sq_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_interval_stopped_mean
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_interval_stopped_second
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_interval_capped_mean_upper
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_interval_survival
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_interval_exit_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exactIntervalEnd_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_interval_end_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_interval_end_mean
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_interval_right_probability
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseGaussian_actual_pdf
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positive_gaussian_first_moment
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorAttemptDensity_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorB_upper
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorB_integral_eq_J
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorJ_hasDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rayDensity_half_inverse
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.intervalRightTimeLaw_le_ray
