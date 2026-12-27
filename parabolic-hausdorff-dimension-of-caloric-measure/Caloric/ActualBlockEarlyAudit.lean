module

public import Caloric.ActualBlockWindowRestriction
public import Caloric.ActualBlockReferenceRestriction
public import Caloric.ActualComponentExit
public import Caloric.ActualPointEarlyLaplace
public import Caloric.ActualRayEarlyBound
public import Caloric.ActualStripEscapeBound
public import Caloric.ActualPointReturnHalf
public import Caloric.ActualPointArrivalFrame
public import Caloric.ActualPointThenAnchorBudget
public import Caloric.ActualLowerRetainedMass
public import Caloric.ActualWaitThenHitBound
public import Caloric.ActualPeriodicAnchorBudget
public import Caloric.ActualCoordinatePeriodicScale
public import Caloric.ActualLocalObstacleTransfer
public import Caloric.ActualCutTimeNull
public import Caloric.ActualLocalGaugeAssembly
public import Caloric.ActualPeriodicSourceSeams
public import Caloric.ActualLowerCoordinateDimension
public import Caloric.ActualLowerRetainedDomain

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTimeBand
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTimeBand_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTimeBand_forward_initial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTimeBand_backward_initial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBand_initial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockWindow_exit_of_full
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockWindow_exit_of_cut
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockWindow_caloric_restrict
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTerminal_exit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockReference_forward_restrict
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockReference_backward_restrict
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockRestriction_exhaustion
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_component_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_component_exitTime
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_component_caloric
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointTimeLaw_Iic
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointTimeLaw_unit_early
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_lower_exp_small
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRayEarly_laplace_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRayEarly_sharp_exponent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointEarly_distance
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualScalarCenteredStrip
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualScalarCenteredStrip_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualScalarStrip_hit_le_two_points
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualScalarCenteredStrip_escape
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateCenteredStrip_escape
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceStrip_escape_small
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pointReturn_one_tail_half
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pointReturn_half_before_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pointReturn_one_tail_lt_three_quarters
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pointReturn_quarter_before_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalTime
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalEvent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalState
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalFullFrame
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalLaw
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalStateLaw
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrival_raw_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalTime_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalEvent_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalState_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalFrame_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalEvent_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrival_fullFrame_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalStateLaw_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPointArrivalStateLaw_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAnchorAfterArrivalState
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAnchorAfterArrivalState_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAnchorAfterArrivalEvent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAnchorAfterArrivalEvent_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_point_anchor_frame_mass_exact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_point_anchor_frame_le_six
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_point_then_anchor_six
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_point_then_anchor_six_strict
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_lower_absorption_six
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_lower_absorption_early
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRightPole_time_sublevel
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_lower_retained_interval_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_lower_choose_retained_interval
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_wait_then_hit_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_nearest_integer
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceBlock
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceBlock_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceBlock_anchor
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodic_next_block
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodic_anchor_in_block
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodic_forward_fourteen
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodic_both_clocks_fourteen
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceBlock_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalCantor_unit_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourcePeriodic_fourteen
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualParabolicDenormalize_dist
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualParabolicDilation
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualParabolicDilation_surjective
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualParabolicDilation_map_gauge_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualForwardScaled_caloric
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualForwardScaled_hitBy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicAxisShift
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceScaledPeriodic
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceScaledPeriodic_membership
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceScaledPeriodic_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceScaledPeriodic_symmetry
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceScaledPeriodic_forward_gauge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceScaledPeriodic_gauge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceScaledPeriodic_fourteen
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_exitPoint_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_local_future_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_local_shifted_exit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_local_obstacle_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_local_cut_obstacle_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cut_time_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_coordinate_null_carrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_local_gauge_assembly
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicRealCarrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicRealCarrier_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicRealCarrier_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicRealCarrier_halfInteger_avoid
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAbsorbingCantor_quarter
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicObstacle_carrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualScaledRealCarrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualScaledRealCarrier_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualScaledRealCarrier_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceScaledPeriodic_carrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceScaledPeriodic_spatial_seam
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceScaledPeriodic_time_seam_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_retained_gauge_upperDim
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_retained_coordinate_upperDim
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateHomeomorph
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateProduct_connected
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLowerTerminalDomain
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLowerComponent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLowerTerminal_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLowerComponent_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLowerRightPole_inside
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLowerComponent_connected
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLower_selected_coordinate
