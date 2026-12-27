module

public import Caloric.ActualRenewalOldInputJoint
public import Caloric.ActualRenewalReferenceScale
public import Caloric.ActualClockTimeReference
public import Caloric.ActualRenewalAnalyticReport
public import Caloric.ActualRenewalProjectedCorrectionL1
public import Caloric.ActualRenewalFirstTerminalDomination
public import Caloric.ActualRenewalAcceptedStateKernel
public import Caloric.ActualRenewalLabelAcceptedState
public import Caloric.ActualRenewalLabelComparison
public import Caloric.ActualNormalizedSiblingGeometry
public import Caloric.ActualNormalizedSiblingComparison
public import Caloric.ActualRenewalTerminalBudget
public import Caloric.ActualRenewalMixedStageBudget

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualJointInputMap_row
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualJointInputMap_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualJointInputMap_weighted
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualJointInputMap_weighted_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalOldInputRecord_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalOldInputRecord_map
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalDescendedInput_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalDescendedInput_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalDescendedInput_energy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalAggregateCorrection_descended_weight
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_time_denormalize_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalOldPrefixJoin_measurePreserving
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalOldPrefixJoin_prefix
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalOldPrefixJoin_tail
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalOldPrefixJoin_agrees
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalFullClock_product_measurePreserving
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalNormalizedOldMap_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalNormalizedOutMap_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_clock_time_reference
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalNormalizedOld_reference_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalNormalizedOut_reference_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalAnalyticPhysicalReport_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalProjectedCorrection_actual_L1
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalExperimentFiniteTail_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalActualJointFiniteTail_weighted
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLastTerminal_le_firstRun
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalAggregateLastTerminal_le_firstRun
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalStateInputProject_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalStateInputElapsed_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalStateInputRecord_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalStateInputSuccess_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalAcceptedStateKernel_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalAcceptedStateKernel_physical_hit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalAcceptedStateKernel_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualFiniteKernelSelector_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLabelAcceptedStateOne_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLabelAcceptedStateIndex_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLabelAcceptedStateKernel_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalStateLabelRecord_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLabelAcceptedOutputKernel_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLabelAcceptedComparison_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualZeroComplete_prefix
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualZeroComplete_tail
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCantorPrefix_mem
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedCantorRep_group
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedCantorRep_label
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedSibling_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedSibling_rep_mem
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedGroupClamp_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedGroupClamp_mem
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedGroupClamp_measure
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedCompactStart_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedIsolatedStart_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedSiblingComparison_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalAggregateTerminal_le_first_and_corrections
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixed_actual_stage_budget
