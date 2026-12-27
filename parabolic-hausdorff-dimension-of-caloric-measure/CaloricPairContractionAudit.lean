module

public import Caloric.ActualPairWeightedTransport
public import Caloric.ActualPairGlobalJensen
public import Caloric.ActualPairMidpoint
public import Caloric.ActualPairSameSide
public import Caloric.ActualPairSplit
public import Caloric.ActualPairLemmaSix

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairContactWeight_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairContactWeight_covariance
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairWeightedJoint_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairWeightedJoint_measurable_eval
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairWeightedJoint_covariance
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairColumn_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairColumn_covariance
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairMeanColumn_constant
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairWeightedJoint_send
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairWeightedJoint_receive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_mean_column
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairGlobalRecord_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairGlobalJoint_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairGlobalRowDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairGlobalJoint_row
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairGlobalRow_cell_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairGlobalSlice_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairGlobalSlice_disjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairGlobalSlice_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPureAction_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPureAction_actual_density
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPureContact_actual_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPure_weighted_energy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairRightCut_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairRightCut_compl_nonempty
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairRightCut_subset
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCutTime_le_accepted
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCutFutureState_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCutFrame_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCut_time_restart
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCut_record_restart
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCut_test_restart
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCut_exit_type
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairSideExpect_closed_right
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCutAbsoluteState_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCut_expect_split
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCut_state_type_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_same_side_dominates
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPoint_neg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPoint_coord_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairRunTest_eq_sideTest
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_right_left_test_dominate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairRun_reflection_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPureAction_same_dominates_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLeftAction_actual_density
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPureAction_add_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.two_extreme_power_comparison
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairSplitAction_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairSplitAction_actual_density
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairSplitAction_power_AE
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.literalPairMoment_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.literalPairFactor_root
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_split_energy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.literal_lemma6_pair
