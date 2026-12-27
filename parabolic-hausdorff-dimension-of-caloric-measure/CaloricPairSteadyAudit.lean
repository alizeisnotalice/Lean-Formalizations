module

public import Caloric.ActualRenewalEtaBound
public import Caloric.ActualPairSteadyScalar
public import Caloric.ActualPairSteadyLabels
public import Caloric.ActualEntropyConvexError
public import Caloric.ActualExteriorJitter

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderWindowDistance_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderWindowFluxIntegral_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderWindowDistance_affine
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderWindowRpow_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderWindow_summable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderWindow_power32_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderWindow_power2_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderWindowFluxIntegral_rewrite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderWindowFluxIntegral_summable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_renewal_eta_sum_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pairEta_cap_scalar
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pairCap_ENNReal_budget
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_steadyRelease_cap_from_rows
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_points_order
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_points_distance
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_left_neg_right
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_right_neg_left
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_left_start_stay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_left_start_cross
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairStay_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCross_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairTotalAttempt_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairTotalAttempt_partial_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairEarlierAge_lower
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pair_earlier_row_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairScalarStage_mono_step
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairScalarStage_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairScalarSteady_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairScalarStage_cap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairScalarSteady_cap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairStay_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCross_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLabelAttempt_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLabelStage_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLabelSteady_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLabelStage_mono_step
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLabelReturn_total
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLabelStage_total
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLabelSteady_total
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_label_sum_cap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPsi_hasDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_proxy_pointwise_jitter
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorB_integrable_unit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sqrt_integral_unit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorJ_upper
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorJ_lower_tail
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorJ_derivative_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorJ_shift_error
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderPalmExcess_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderPalmExcess_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderPalmExcess_exact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.olderPalmExcess_mean
