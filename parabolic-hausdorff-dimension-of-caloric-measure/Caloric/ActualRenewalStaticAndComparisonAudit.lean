module

public import Caloric.ActualRenewalNormalizedListBridge
public import Caloric.ActualRenewalOldPhaseReassembly
public import Caloric.ActualRenewalComparisonSampling
public import Caloric.ActualRenewalStaticBase
public import Caloric.ActualRenewalStaticBaseContinuation
public import Caloric.ActualRenewalStaticFirstStageBudget
public import Caloric.ActualRenewalStaticBaseRay
public import Caloric.ActualRecordedKernelJoint
public import Caloric.ActualRenewalFiniteTailKernelTest
public import Caloric.ActualRenewalFirstRunComparison
public import Caloric.ActualRenewalComparisonJointKernel
public import Caloric.ActualRenewalComparisonExperiment
public import Caloric.ActualRenewalComparisonSupport
public import Caloric.ActualRenewalFirstRunJointIdentity

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListScale_eq_pow
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedListDomain_eq_renewalTail
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalTailDomain_eq_normalizedList
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalTailExit_eq_normalizedList
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalTailKernel_eq_normalizedList
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalRestoreInput_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalRestoreInput_project
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalRestoreInput_newest
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalRestoreInput_lintegral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonRawScalar_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonRawScalar_independent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonState_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonState_location_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticCarrierDomain_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticCarrierDomain_compl_nonempty
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticBaseHit_mass_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticBaseHit_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticBaseGrouped_time_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticBaseGrouped_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticBaseGrouped_physical
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticBase_to_firstLevel
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticPrevious_state_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticPrevious_experiment_bind
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticPrevious_experiment_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticFirst_terminal_group_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticFirst_terminal_pool
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticFirst_stage_budget
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalCantor_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalCantor_nonpositive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticExit_eq_zero_return
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticRightPole_ray_elapsed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualStaticRightPole_time_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalRayOne_density_le_four
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRenewalBase_density_energy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRecordedKernelJoint_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRecordedKernelJoint_add
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRecordedKernelJoint_test
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalActualJointFiniteTail_test
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalLastTail_normalized_domain
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNormalizedCompactOutput_physical
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonParam_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonSampleState_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonOutRecord_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonInRecord_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonOpen_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonKernels_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonRestoreExperiment_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparison_experiment_lintegral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonSample_group_ae
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonCompactJoint_test
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalComparisonCompactJoint_eq
