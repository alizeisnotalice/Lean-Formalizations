module

public import Caloric.ActualRenewalMixedSource
public import Caloric.ActualRenewalMixedPrevious
public import Caloric.ActualRenewalNestedMarkov
public import Caloric.ActualRenewalNestedList
public import Caloric.ActualRenewalSampledContinuation
public import Caloric.ActualRenewalGroupedContinuationSum

@[expose] public section


-- Direct standard-axiom trust audit for actual mixed and nested physical hit laws.
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedHitSuccess_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedHitRecord_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedHitKernel_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedGroupedHitKernel_CDF_past
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedGroupedHitKernel_time_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedHitKernel_closed_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedGroupedHitKernel_closed_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedGroupedHitKernel_group_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedPrevious_inputs
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedPrevious_joint_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedPrevious_correction_L1
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalExitSuccess_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalExitRecord_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalHitKernel_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalHitKernel_measure
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalHitKernel_frame
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalHitKernel_bind_map
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNestedPhysical_record
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNestedPhysicalHitKernel_bind
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualNestedPhysicalHitKernel_bind_entrance
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalForgetNewest_domain_subset
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalPhysicalReport_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedHitKernel_physical_bind
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedNextHit_restarted
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalKernelGroupQuantile_joint_carrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalReportLift_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalScalarReportCoord_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalReportLift_report_inverse
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedPrevious_state_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSampledPhysicalHit_bind
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedPrevious_group_physical
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalExperimentScalarReport_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedPrevious_experiment_bind
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalHitKernel_spatial_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGroupedPhysical_bind_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalScalarReportCoord_mem_carrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedNextHit_group_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.renewalMixedGroupExperimentOutput_sum
