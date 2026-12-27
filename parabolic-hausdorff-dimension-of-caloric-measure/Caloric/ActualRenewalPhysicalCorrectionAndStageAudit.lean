module

public import Caloric.ActualListNormalizedPhysicalIdentity
public import Caloric.ActualRenewalFixedAnalyticTail
public import Caloric.ActualRenewalProjectedLiveTailL7
public import Caloric.ActualRenewalPhysicalL7Bounds
public import Caloric.ActualRenewalCorrectionStrong
public import Caloric.ActualRenewalCorrectionInterpolation
public import Caloric.ActualRecordedKernelInputGate
public import Caloric.ActualRenewalFirstRunOpenGate
public import Caloric.ActualRenewalLiteralGroups
public import Caloric.ActualRenewalLiteralInputEnergy
public import Caloric.ActualRenewalLiteralStages
public import Caloric.ActualRenewalLiteralParentEnergy
public import Caloric.ActualRenewalLiteralInputBudget
public import Caloric.ActualRenewalLiteralInputs
public import Caloric.ActualRenewalLiteralStageDomination
public import Caloric.ActualRenewalIsolatedPhysicalIdentity
public import Caloric.ActualRenewalIsolatedPhysicalTests

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.listFixedPhysicalOutput_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.listFixedPhysicalJoint_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualListJointTransport_fixedPhysical_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalFullClock_analyticTail
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalFixedAnalyticTail_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_scaled_nested_lintegral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalFullClock_nested_lintegral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_nested_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_prefix_section_receiver
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalProjectedAggregateLiveTail_normalized_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalOutNormalized_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalOutNormalized_cancel
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalL7Row_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalL7Row_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalL7Row_align
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalProjectedL7_row
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalProjectedL7_column
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalProjectedCorrection_le_live
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalProjectedL7_positive_subkernel
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalActualCorrection_qNorm
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCompProd_input_restrict
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRecordedKernelJoint_input_restrict
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonOutputGate_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonOutputGate_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalActualFirstRun_projected_restrict_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonCompactJoint_open_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralGroup_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralGroup_subset
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralGroup_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralGroup_disjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralRep_mem
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralGroup_normalized
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralGroup_label_relative
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralGroup_parent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalCantorLabel_parent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralGroupedKernel_label_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralGrouped_time_label
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralGrouped_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralInput_canonical_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralStageKernel_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralStageKernel_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralStage_group_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralStage_group_succ
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralOldDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualWordParent_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualWordParent_child
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralChildParentKernel
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLiteralParentDensity_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralOldDensity_canonical
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralOldDensity_energy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralSibling_energy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralChild_energy_le_parent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralStageLocation_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralFullDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralFullDensity_ind
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralStageLocation_ind
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralInput_descended
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralInput_olderClosed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralInput_adapted
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralReport_label_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralStage_full_domination
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualLiteralStage_projected_domination
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedCantorRep_physical
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedSibling_physical
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedIsolatedOutput_physical
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalSiblingPoint_distinct
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalSiblingState_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedIsolatedOutput_physical_test
