module

public import Caloric.ActualPairReflect
public import Caloric.ActualPairPhaseState
public import Caloric.ActualPairAttemptReceiver
public import Caloric.ActualPairOpenGate
public import Caloric.ActualWindowTransfer
public import Caloric.ActualPairReleaseFlow
public import Caloric.ActualPairClosedGate
public import Caloric.ActualPairTerminalFlow
public import Caloric.ActualRenewalInfiniteInput
public import Caloric.ActualPairSteadyIdentity
public import Caloric.ActualPairUnitInput
public import Caloric.ActualPairFullPureOutput

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.symmetricPair_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.symmetricPair_neg_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.symmetricPair_domain_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.reflectSpatialTrajectory
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.symmetricPair_exit_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairSideTest_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairSideTest_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairSideExpect_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_midpoint_equal
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalPair_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPoint_mem
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.linePoint_injective
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPoint_coord
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalPair_is_two
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOpenState_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairAgeState_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_openState_cycle
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_openState_live
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_openState_residual
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_staticDomain_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_closure_releaseFrame
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_shift_releaseFrame
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_staticReturn_releaseFrame
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_stateNext_time
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_stateNext_coord
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairAttemptGate_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physical_pair_attempt_density_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPhysicalKernel_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_attempt_transport
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lintegral_reflected_unit_interval
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOpenAge_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOpenAge_gate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOpenAge_disjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairAge_open_reflection
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairAttempt_lintegral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_openAttempt_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLabelAttempt_nonpos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.older_openAge_term_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.earlierWindow_tsum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_window_Tonelli
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_window_Tonelli_variable_target
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairReleaseWeightMeasure_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairWindowKernel_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairWindowKernel_old_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairRetryKernel_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_label_return_reindexed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLabelReturn_fixed_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_release_flow
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairSwitchAges_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairClosedWindowAge_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairClosedWindowAge_disjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairClosedGate_iff_off_switch
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairClosedGate_measure_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lintegral_translated_open_interval
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_closedAttempt_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairClosedWindowKernel_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairTerminalKernel_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastAndPresentWindow_tsum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.later_release_cannot_terminal
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_closed_return_reindexed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairClosedReturn_fixed_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairClosedWeightMeasure_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_terminal_flow
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_subkernel_iterate_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalFullOutputMeasure_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalFullOutputMeasure_series_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairReleaseWeightMeasure_add
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairClosedWeightMeasure_add
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_bind_finset_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_label_stage_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_tsum_iSup_nat_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_steady_release_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairAbsoluteClosed_disjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairAbsolute_open_closed_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairDirectOpen_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairDirectClosed_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_unit_input_partition
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOpenPiece_live_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairAgeState_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairClosedPiece_carrier_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairDirectOpen_restrict_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairDirectClosed_restrict_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairRetryKernel_at_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairTerminalKernel_at_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairDirectClosed_bind_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairClosedPure_iterate_terminal_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_iterate_add
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_full_pure_output
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_measure_sum_series_reorder
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_bind_add_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_measure_bool_sum
