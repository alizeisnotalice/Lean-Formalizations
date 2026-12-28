module
public import R552.ActualBoundaryRootDerivative
public import R552.ActualCapacityComplete
public import R552.ActualCapacityCutBottom
public import R552.ActualCapacityCutDisjoint
public import R552.ActualCapacityCutMap
public import R552.ActualCapacityHeightControl
public import R552.ActualCapacityInverseHeight
public import R552.ActualCircleIntegralFunctional
public import R552.ActualComparisonNumerics
public import R552.ActualDiskAnalyticPower
public import R552.ActualDiskBoundaryRoots
public import R552.ActualDiskFactorization
public import R552.ActualDiskInteriorRoots
public import R552.ActualDiskMobius
public import R552.ActualDiskRootFree
public import R552.ActualMobiusHaar
public import R552.ActualRadialFactorDerivative
public import R552.ActualSmallExponentCutDomain
public import R552.ActualSmallExponentNumericalBudget
public import R552.ActualUniformDomain
public import R552.ActualUniformGrowth
public import R552.ActualUniformHeight
public import R552.ActualUniformInverse
public import R552.ActualUniformStrip
public import R552.ActualWeightedDiskChange
public import R552.ActualWeightedDiskMinimum
@[expose] public section
noncomputable section

#check R552.actual_uniformMap_int_period
#check R552.actual_uniformMap_boundary_not_image
#check R552.actual_uniformMap_avoids_all_arcs
#check R552.actual_uniformDomain_above
#check R552.actual_uniformDomain_upward
#check R552.actual_uniformMap_image_preconnected
#check R552.actual_uniformMap_image_has_high_point
#check R552.actual_uniformMap_image_subset_domain
#check R552.actual_uniformDomain_join_vertical
#check R552.actual_uniformDomain_join_above
#check R552.actual_uniformDomain_pathConnected
#check R552.actual_uniformMap_boundary_output_in_tooth
#check R552.actual_uniformMap_no_finite_boundary_limit
#check R552.actual_uniformMap_bounded_preimages
#check R552.actual_uniformMap_image_rel_closed
#check R552.actual_uniformMap_image_eq
#check R552.uniformSlope_pos
#check R552.uniformHerglotz_zero
#check R552.uniformHeightRatio_pos
#check R552.actual_uniformMap_im
#check R552.actual_uniformMap_real_drift
#check R552.actual_uniformHeight_continuousAt_zero
#check R552.actual_uniformHeight_upper_control
#check R552.actual_uniformHeightRatio_seam_limit
#check R552.actual_uniformMap_endpoint_im_atBot
#check R552.uniformHerglotz_real
#check R552.periodicExp_imaginary
#check R552.uniformHerglotz_height
#check R552.actual_uniformHeightR_range
#check R552.uniformRadiusR_limit_at_one
#check R552.uniformRadiusR_limit_at_zero
#check R552.uniformHeightR_limit_at_zero
#check R552.uniformHeightR_limit_atTop
#check R552.uniformToothInverse_right
#check R552.uniformToothInverse_left
#check R552.uniformToothDomain_open
#check R552.uniformToothInverse_derivative
#check R552.uniformToothInverse_derivative_real_pos
#check R552.uniformToothInverse_analytic
#check R552.uniformToothInverse_period
#check R552.uniformToothMap_reflect
#check R552.uniformToothMap_axis
#check R552.uniformToothMap_horizontal_derivative
#check R552.uniformToothMap_horizontal_strictMono
#check R552.uniformToothMap_channels
#check R552.uniformToothMap_center
#check R552.uniformToothMap_vertical_strip_iff
#check R552.uniformToothDomain_channel
#check R552.capacityCut_left_half_tooth
#check R552.capacityCut_uniformTwo_left_half
#check R552.actualToothDomain_mid_reflect_iff
#check R552.uniformTwo_domain_negative_reflect
#check R552.capacityCut_domain_iff
#check R552.capacityCutPhysical_domain
#check R552.actualToothD
#check R552.actual_correction_uniform_height
#check R552.actualToothMap_height_uniform
#check R552.uniformToothMap_height_uniform
#check R552.actualToothMap_height_bounded
#check R552.uniformToothMap_height_bounded
#check R552.actual_log_pi_half_upper
#check R552.actual_exp_one_twenty_eight_lower
#check R552.actual_negative_entropy_point
#check R552.actual_degree_two_scalar_entropy
#check R552.angleFactor
#check R552.angleFactor_nonnegative
#check R552.angleFactor_upper
#check R552.smallExponentError
#check R552.errorAmplitude_mono
#check R552.small_error_large_dimension
#check R552.small_error_large_dimension_lower
#check R552.small_error_d3_case_one
#check R552.small_error_d3_case_two
#check R552.small_error_d3_ten_term_lower
#check R552.weightedCircleFunctional
#check R552.circleFunctional_eq_of_fourier
#check R552.reflected_factor_boundary_norm
#check R552.reflected_factor_disk_sq
#check R552.actual_disk_minimizer_no_interior_roots
#check R552.radialFactor_sq
#check R552.radialFactor_sq_expand
#check R552.radialFactor_nonzero
#check R552.radialFactorDeriv
#check R552.radialFactor_hasDerivAt
#check R552.radialFactor_deriv_one
#check R552.radialFactor_deriv_abs_bound
#check R552.realRpow_measurable
#check R552.radialFactor_bound_uniform
#check R552.boundaryRootObjective
#check R552.boundaryRootObjective_deriv
#check R552.interiorFactorSq
#check R552.interiorFactorSq_eq
#check R552.interiorFactor_rpow_deriv_one
#check R552.boundaryRootReplacement
#check R552.boundaryRootReplacement_eval
#check R552.boundaryRootReplacement_moment
#check R552.boundaryRootReplacement_degree
#check R552.boundaryRootRatio
#check R552.boundaryRootRatio_deriv_pos
#check R552.actual_disk_minimizer_no_boundary_root
#check R552.actual_disk_minimizer_closed_rootfree
#check R552.diskMobius
#check R552.diskMobius_den_ne
#check R552.diskMobius_norm_le
#check R552.diskMobius_norm_one
#check R552.diskMobius_den_identity
#check R552.diskMobius_involution
#check R552.diskMobius_norm_den_eq
#check R552.mobiusPolynomial
#check R552.mobiusPolynomial_degree
#check R552.mobiusPolynomial_eval
#check R552.mobiusPolynomial_zero
#check R552.circleMobius
#check R552.circleMobius_toCircle
#check R552.circleMobius_continuous
#check R552.circleMobius_involutive
#check R552.circlePoisson
#check R552.circlePoisson_continuous
#check R552.diskMobius_diffContOnCl
#check R552.actual_fourier_nat_circle
#check R552.circleMobius_fourier_nat
#check R552.circlePoisson_fourier_nat
#check R552.circleMobius_fourier_all
#check R552.actual_mobiusHaar_continuous
#check R552.diskWeightedObjective
#check R552.circlePoisson_explicit
#check R552.actual_mobiusHaar_real
#check R552.weightedObjective_mobius
#check R552.diskWeightedMinimum
#check R552.mobiusPolynomial_inverse_normalized
#check R552.diskWeightedMinimum_actual_attained
#check R552.actual_weightedDisk_rootfree
#check R552.actual_weighted_factorization
#check R552.diskFactorLog
#check R552.diskAnalyticLog
#check R552.diskAnalyticPower
#check R552.diskFactor_re_pos
#check R552.diskFactor_slit
#check R552.diskFactorLog_analyticAt
#check R552.diskAnalyticPower_analyticAt
#check R552.diskAnalyticPower_zero
#check R552.diskAnalyticPower_ne_zero
#check R552.diskFactorLog_real
#check R552.diskAnalyticPower_norm_sq
#check R552.actualCapacityInverse
#check R552.actualToothInverse_strip_closed
#check R552.actualCapacityInverse_range
#check R552.actualCapacityInverse_height
#check R552.actualCapacityInverse_upper
#check R552.capacityCutMap
#check R552.capacityCutMap_analyticAt
#check R552.capacityCutMap_injOn
#check R552.capacityCutMap_range
#check R552.capacityCutPhysical_strict_range
#check R552.capacityCut_no_interior_overlap
#check R552.capacityCut_bottom
#check R552.capacityCut_image_null_side
#check R552.capacityCut_images_aedisjoint
#check R552.capacityCut_vertical_mono
#check R552.actual_tooth_capacity_bound
