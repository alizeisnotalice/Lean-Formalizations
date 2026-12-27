module

public import Caloric.ActualOuterPotential
public import Caloric.ActualCenteredPowerIntegral
public import Caloric.ActualAmbientDimension
public import Caloric.ActualHeatDifferentialCore
public import Caloric.ActualHeatDerivativeDecay
public import Caloric.ActualUnitTaylor
public import Caloric.ActualKernelTaylor
public import Caloric.ActualPastKernel
public import Caloric.ActualPastTaylorIntegral
public import Caloric.ActualContactGrowth
public import Caloric.ActualContactLemma

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.outerPotentialRadius_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.outerPotentialRadius_succ
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.outerPotentialRadius_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ball_compl_subset_outer_annulus
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.outerPotential_dyadic_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.centered_growth_global
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.centeredLocalCoef_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.centeredOuterCoef_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_bochner_of_norm_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_centered_local_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_centered_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_centered_outer_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.paraVolumeFactor_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.paraVolume_ball_simple
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_fixed_radius_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_para_ball_dim_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_para_ambient_dim_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_upperDim_le_ambient
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalHeat_spatial_hasFDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_line_deriv
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_time_hasDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatDerivativeConstant_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalizedHeat_derivative_decay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatSpatialGradient_decay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatTime_deriv_zero_lag
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatTime_hasDerivAt_off_origin
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatTimeDerivative_decay_positive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_lineSecond_decay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_unit_second_order_remainder
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_unit_first_difference
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.parabolicRadius_distance
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.parabolicRadius_perturb
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.spatialSecondConstant_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.timeFirstConstant_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_line_hasDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_lineFirst_hasDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_spatial_remainder
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_time_difference
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_parabolic_remainder
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.paraShift_dist
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.paraShift_time
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastHeat_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastGradient_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastHeat_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastHeat_self
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastGradient_self
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gradientDecayConstant_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.remainderDecayConstant_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastHeat_norm_decay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastGradient_norm_decay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastHeat_remainder
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastHeat_integrable_from_convolution
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastHeat_integral_eq_convolution
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastGradient_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastTaylorError_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.centeredOuterCoef_scale
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.centeredOuterCoef_scale_real
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_power_balance
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastTaylorConstant_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_inner_integral_right
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_past_far_remainder_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_past_integrated_taylor
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactGrowthConst_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_G_taylor_upper
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_nonnegative_tangent_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_growth_at
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.uniform_centered_growth_global
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_lemma
