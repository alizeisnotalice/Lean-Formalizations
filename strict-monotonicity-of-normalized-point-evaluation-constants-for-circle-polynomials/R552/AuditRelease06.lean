module
public import R552.ActualCapacityConstants
public import R552.ActualContactMonotonicity
public import R552.ActualDiskAnalyticZeros
public import R552.ActualDiskBoundaryTransform
public import R552.ActualDiskCauchy
public import R552.ActualDiskCauchyAlgebra
public import R552.ActualDiskCauchyDerivative
public import R552.ActualDiskCauchyEquation
public import R552.ActualDiskCauchyExtension
public import R552.ActualDiskCauchyOrder
public import R552.ActualDiskComparisonFinish
public import R552.ActualDiskDNInequality
public import R552.ActualDiskDNMean
public import R552.ActualDiskDNReceiver
public import R552.ActualDiskDerivativeRootBound
public import R552.ActualDiskExactDivisor
public import R552.ActualDiskExtendedTransform
public import R552.ActualDiskFactorPhase
public import R552.ActualDiskLogDerivative
public import R552.ActualDiskPeriodicRolle
public import R552.ActualDiskPhaseCount
public import R552.ActualDiskPoissonLimit
public import R552.ActualDiskRMEquation
public import R552.ActualDiskStationaryMoments
public import R552.ActualDiskTransformWide
public import R552.ActualDiskTrigRootCount
public import R552.ActualDiskZeroPhaseCount
public import R552.ActualWeightedComplexStationarity
public import R552.ActualWeightedStationarity
@[expose] public section
noncomputable section

#check R552.actual_norm_power_line_nonzero
#check R552.actual_weighted_stationarity_real
#check R552.uniformMoment_integral
#check R552.uniformMoment_one
#check R552.uniformMoment_two
#check R552.uniformD_one
#check R552.uniformD_two
#check R552.uniformD_ge_one
#check R552.actual_tooth_capacity_displacement_bound
#check R552.diskKernel
#check R552.diskH
#check R552.weightedCauchy
#check R552.diskKernel_den_ne
#check R552.diskH_den_ne
#check R552.diskH_den_ne_inside
#check R552.diskH_kernel_conj
#check R552.disk_kernel_h_product
#check R552.disk_kernel_conj_h_product
#check R552.diskKernel_continuous_circle
#check R552.diskH_continuous_circle
#check R552.weightedCauchy_zero
#check R552.diskH_mean
#check R552.weightedCauchy_h_product
#check R552.weightedCauchy_conj_h_product
#check R552.diskBoundaryDensity
#check R552.diskBoundaryHerglotz
#check R552.diskCauchyTransform
#check R552.diskTheta
#check R552.diskBoundaryDensity_continuousOn
#check R552.diskBoundaryDensity_pos
#check R552.diskBoundaryDensity_probability
#check R552.diskBoundaryHerglotz_analytic
#check R552.diskCauchyTransform_re_gt_half
#check R552.diskTheta_norm_lt_one
#check R552.analyticAnnularDensity
#check R552.analyticAnnularDensity_eq
#check R552.analyticAnnularDensity_analytic
#check R552.annularCauchyProjection
#check R552.annularCauchyProjection_contour_eq
#check R552.annularCauchyProjection_analytic
#check R552.actual_diskCauchyProjection_eq
#check R552.lower_contact_right_step
#check R552.lower_contact_left_step
#check R552.strictAntiOn_of_right_contact
#check R552.strictMonoOn_of_left_contact
#check R552.diskAnalyticPower_wider
#check R552.actual_disk_extended_transform
#check R552.disk_boundary_radial_deriv_ge
#check R552.disk_boundary_radial_deriv_le
#check R552.actual_disk_norm_bound
#check R552.actual_disk_nonzero_norm_lower
#check R552.diskRadialU
#check R552.diskRadialV
#check R552.actual_disk_DN_min_signs
#check R552.actual_disk_DN_max_signs
#check R552.actual_disk_E_mean
#check R552.diskDNEquation
#check R552.disk_DN_min_algebra
#check R552.disk_DN_max_algebra
#check R552.actual_disk_DN_strict
#check R552.actual_disk_DN_mean_consequence
#check R552.radialComparisonFunction
#check R552.radialComparisonFunction_continuousOn
#check R552.radialComparisonFunction_limit_one
#check R552.radialComparisonFunction_strict_upper_receiver
#check R552.radialComparisonFunction_strict_lower_receiver
#check R552.actual_disk_phase_count
#check R552.diskReflectedPoly
#check R552.diskReflectedPoly_degree
#check R552.diskReflectedPoly_eval
#check R552.diskImagNumerator
#check R552.diskImagNumerator_degree
#check R552.diskImagNumerator_eval
#check R552.complex_im_div_eq_zero_iff
#check R552.actual_rational_imaginary_circle_zeros
#check R552.actual_analytic_disk_zeros
#check R552.phaseUnit
#check R552.phaseUnit_norm
#check R552.phaseUnit_add
#check R552.phaseUnit_zero
#check R552.phaseUnit_neg
#check R552.phaseUnit_period
#check R552.phaseUnit_coe
#check R552.phaseFactor
#check R552.phaseFactorWeight
#check R552.phaseFactor_continuous
#check R552.phaseFactor_gain
#check R552.phaseFactor_representation
#check R552.phaseUnit_nat_mul
#check R552.phaseUnit_finset_sum
#check R552.phaseUnit_re
#check R552.actual_disk_zero_order_count
#check R552.circleCoord
#check R552.actual_poisson_circle_nonneg
#check R552.actual_poisson_circle_continuous
#check R552.actual_poisson_circle_integral
#check R552.actual_poisson_radial_far
#check R552.actual_disk_poisson_radial_limit
#check R552.actual_weighted_stationarity_complex
#check R552.diskCauchyTransform_eq_weightedCauchy
#check R552.actual_disk_extended_transform_boundary
#check R552.diskFactorPolynomial
#check R552.diskFactorPolynomial_degree
#check R552.diskFactorPolynomial_eval
#check R552.diskFactorPolynomial_split
#check R552.actual_disk_stationary_moments
#check R552.actual_circle_projection_eq
#check R552.diskConjRatio
#check R552.diskConjRatio_continuousOn
#check R552.diskConjRatio_conj_eq
#check R552.actual_conj_moment_zero
#check R552.diskOrderRemainder
#check R552.diskOrderRemainder_analytic
#check R552.diskOrderRemainder_eq
#check R552.actual_disk_remainder_start
#check R552.actual_disk_remainder_step
#check R552.actual_disk_remainder_iterate
#check R552.actual_disk_transform_order
#check R552.actual_disk_periodic_rolle
#check R552.actual_disk_periodic_rolle_le
#check R552.diskFactorLogDerivative
#check R552.diskKDerivative
#check R552.diskK
#check R552.diskFactorLog_hasDerivAt
#check R552.diskAnalyticLog_hasDerivAt
#check R552.diskAnalyticPower_hasDerivAt
#check R552.diskK_factor_formula
#check R552.diskFactorLogDerivative_eq_poly
#check R552.diskK_angular_log_density
#check R552.actual_disk_extended_transform_wider
#check R552.diskKDen
#check R552.diskKNum
#check R552.diskKNum_degree
#check R552.diskKDen_degree
#check R552.diskKNum_ne_zero
#check R552.diskKDen_ne_zero
#check R552.diskK_eq_rational
#check R552.diskK_rational_analytic
#check R552.diskK_im_not_identically_zero
#check R552.actual_disk_density_level_root_bound
#check R552.actual_disk_transform_order_lower
#check R552.actual_disk_transform_real_zero_bound
#check R552.actual_disk_transform_not_zero
#check R552.actual_disk_order_saturates
#check R552.diskRKernel
#check R552.actual_weightedCauchy_hasDerivAt
#check R552.disk_circle_hasDerivAt
#check R552.disk_conj_circle_hasDerivAt
#check R552.diskKernel_angular_hasDerivAt
#check R552.diskDensity_complex_angular_hasDerivAt
#check R552.actual_disk_RM_projection
#check R552.diskHReverse
#check R552.diskKReverse
#check R552.diskHReverse_boundary
#check R552.diskKReverse_boundary
#check R552.circle_multiset_mul_integral
#check R552.actual_disk_k_projection
#check R552.actual_disk_conj_k_projection
#check R552.actual_boundary_eq_of_inner_finite
#check R552.diskH_continuousAt_boundary
