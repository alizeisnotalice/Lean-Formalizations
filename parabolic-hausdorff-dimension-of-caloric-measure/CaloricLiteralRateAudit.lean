module

public import Caloric.ActualOrdinaryDifferential
public import Caloric.ActualPositiveHeatClassical
public import Caloric.ActualHeatCutIBP
public import Caloric.ActualHeatFundamental
public import Caloric.ActualHeatDistribution
public import Caloric.ActualMollifiedHeatEquation
public import Caloric.ActualEntropyEnergy
public import Caloric.ActualContactCutoff
public import Caloric.ActualMollifierGradient
public import Caloric.ActualRateLemma
public import Caloric.ActualLiteralRateLemma

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_contDiff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinarySecond_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_IBP_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_IBP_two
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_chain
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_mul
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinarySecond_chain
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physGradientSq_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physLap_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physAdjoint_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physDefect_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physLap_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physAdjoint_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_local_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_eventually_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinarySecond_local_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physAdjoint_local_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physDefect_local_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_phys_IBP
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_phys_chain
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalKernel_contDiffAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.truncatedPhysicalHeat_contDiff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.truncatedPhysicalHeat_eventually_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_line_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalKernel_spatial_partial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalKernel_temporal_partial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.truncatedPhysicalHeat_spatialSecond
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.truncatedPhysicalHeat_classical
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeGraph_contDiff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeGraph_spacePartial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveTimeGraph_timePartial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatCutTest_spacePartial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatCutTest_spaceSecond
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatCutTest_adjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.positiveHeat_cutoff_identity
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalKernel_cut_trace
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalKernel_cut_adjoint_limit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_heat_fundamental
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_translate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinarySecond_translate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physAdjoint_translate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_heat_fundamental_shift
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_zero_off_tsupport
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinarySecond_zero_off_tsupport
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physAdjoint_zero_off_tsupport
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_G_distributional
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarPhysicalConvolution_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_convolution
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinarySecond_convolution
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physDefect_convolution
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinarySecond_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physAdjoint_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinaryPartial_add_const
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physDefect_add_const
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.reflected_mollifier_positive_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_mollified_heat_equation
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalEntropyPrimitive_deriv
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physDefect_entropy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_physGradientSq_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_entropy_integrated
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_smooth_entropy_energy_identity
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_smooth_entropy_error_uniform
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_cutoff_exists
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualParaUnscaleLinear_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualParaUnscaleLinear_spatial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_spatial_partial
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.baseDerivativeL1_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.mollifier_spatial_derivative_L1
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_derivative_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMollifier_derivative_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ordinary_integral_reflect_shift
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothV_spatial_partial_band
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSmoothV_gradientSq_band
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_log_scale_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_small_scale_events
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_rate_liminf_from_eventual
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_rate_limsup_from_eventual
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_rate_lemma_for_cutoff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_spatial_gradient_energy_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_geometric_cutoff_source_conditions
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_literal_rate_lemma
