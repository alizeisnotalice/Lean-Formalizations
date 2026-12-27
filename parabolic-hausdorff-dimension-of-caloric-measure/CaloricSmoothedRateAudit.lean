module

public import Caloric.ActualHeatWindow
public import Caloric.ActualHeatTrace
public import Caloric.ActualHeatTraceLimit
public import Caloric.ActualSourceFubini
public import Caloric.ActualMollifier
public import Caloric.ActualMollifierBand
public import Caloric.ActualMollifierFubini
public import Caloric.ActualMollifierSourceBudget
public import Caloric.ActualSmoothedRateBudget
public import Caloric.ActualSmoothHalfspace
public import Caloric.ActualContactRateReceiver

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.shiftedPhysicalHeat_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.shiftedPhysicalHeat_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.shiftedPhysicalHeat_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physical_heat_mass_time_le_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physical_heat_window_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physical_heat_window_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physical_heat_test_window
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physical_heat_compact_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physical_heat_joint_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualHeatTrace_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualHeatTrace_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualHeatTrace_eq_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeCut_contDiff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeCut_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeCut_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeCut_range
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeCut_monotone
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeCut_deriv_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeCut_deriv_off
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeCut_deriv_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeCut_deriv_integral_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTimeSequence_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTimeSequence_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_positive_cut_approx_identity
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_heat_trace_cut_limit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_heat_source_joint_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_exitConvolution_test_fubini
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_G_test_subtraction
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBaseMollifier_contDiff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBaseMollifier_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBaseMollifier_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBaseMollifier_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_contDiff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_support_radius
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_radius_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualParaUnscale_map_volume
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryGreen_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryGreen_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryGreen_locallyIntegrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothV_contDiff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothGreen_integrand_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothF_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothF_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothV_positive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_shift_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_reverse_shift_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_source_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothF_global_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothF_contact_band
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothV_contact_band
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceKernel_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceKernel_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceKernel_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceKernel_integral_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceKernel_lintegral_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothF_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_mollifier_weight_fubini
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceAverage_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceAverage_const
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_weight_upper
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_weight_lower
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothF_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.weightedSmooth_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.weightedSmooth_logV_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_smooth_mass_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_log_mul_pow
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_weighted_log_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_smooth_entropy_finite_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_smooth_negative_logV_finite_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.elapsedExitMeasure_univ_le_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothGreen_upper
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothV_positive_halfspace
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_rate_receiver
