module
public import R552.ActualBoundaryRootDerivative
public import R552.ActualCircleFinal
public import R552.ActualCircleIntegralFunctional
public import R552.ActualDegreeOneCrosswalk
public import R552.ActualDegreeOneMonotone
public import R552.ActualDegreeTwoFinal
public import R552.ActualDiskAuxiliaryE
public import R552.ActualDiskBlaschkeQuotient
public import R552.ActualDiskBoundaryCalculus
public import R552.ActualDiskBoundaryRoots
public import R552.ActualDiskDNAlgebra
public import R552.ActualDiskDNAnyDelta
public import R552.ActualDiskInteriorRoots
public import R552.ActualDiskMinimumDN
public import R552.ActualDiskRMEquation
public import R552.ActualDiskRadialObjective
public import R552.ActualDiskRootFree
public import R552.ActualDiskTheorem
public import R552.ActualDiskWDerivative
public import R552.ActualExponentTwoComplete
public import R552.ActualLargeExponentComplete
public import R552.ActualRadialFactorDerivative
public import R552.ActualSmallExponentComplete
public import R552.ActualSmallExponentialPrimitive
public import R552.ActualSmallForwardData
public import R552.ActualSmallForwardFullF
public import R552.ActualSmallForwardGeometry
public import R552.ActualSmallForwardMass
public import R552.ActualSmallForwardReflectRoots
public import R552.ActualSmallLowerGData
public import R552.ActualSmallMiddleChannel
public import Solution
@[expose] public section
noncomputable section

#check R552.diskHReverse_continuousAt_boundary
#check R552.diskK_continuousAt_boundary
#check R552.diskKReverse_continuousAt_boundary
#check R552.diskH_poisson_boundary
#check R552.actual_disk_RM_boundary
#check R552.diskPoissonSum
#check R552.diskPoisson_positive
#check R552.diskPoissonSum_positive
#check R552.diskH_re_poisson
#check R552.diskK_re_poisson
#check R552.diskBlaschkeFactor
#check R552.diskBlaschke_product
#check R552.diskBlaschkeFactor_hasDerivAt
#check R552.diskBlaschkeProd_hasDerivAt
#check R552.diskBlaschke_hasDerivAt
#check R552.diskBlaschke_analytic
#check R552.diskAuxiliaryE
#check R552.diskAuxiliaryE_analytic
#check R552.diskAuxiliaryE_ne_zero
#check R552.diskAuxiliaryE_zero
#check R552.diskTheta_norm_algebra
#check R552.diskAuxiliaryE_boundary_norm
#check R552.actual_closed_disk_deriv_eq_of_eqOn
#check R552.diskRadialU_hasDerivAt
#check R552.actual_disk_DN_complex_algebra
#check R552.actual_disk_DN_real_algebra
#check R552.actual_disk_E_log_derivative
#check R552.actual_disk_J_log_derivative
#check R552.actual_disk_DN_equation
#check R552.actual_disk_E_mean_I_gt_one
#check R552.actual_disk_DN_mean_any_delta
#check R552.radialFactor_hasDerivAt_interior
#check R552.diskH_re_radial
#check R552.diskWeightedRadialDerivative
#check R552.diskWeightedRadialDerivative_formula
#check R552.actual_weightedObjective_hasDerivAt
#check R552.actual_weightedObjective_derivative_delta
#check R552.actual_disk_minimum_DN
#check R552.actual_disk_contact_derivative
#check R552.actual_disk_contact
#check R552.actual_radialComparison_strict_upper
#check R552.actual_radialComparison_strict_lower
#check R552.literal_disk_comparison
#check R552.diskBlaschke
#check R552.diskThetaExtended
#check R552.diskFactorPolynomial_nonzero
#check R552.diskBlaschke_norm_one
#check R552.actual_disk_factor_residual
#check R552.diskThetaExtended_nonzero_den
#check R552.actual_disk_J_exists
#check R552.actual_circle_derivative_integral_zero
#check R552.diskK_continuousOn
#check R552.actual_disk_im_mean_zero
#check R552.diskH_multiset_continuous_circle
#check R552.diskH_multiset_integral
#check R552.actual_disk_delta_real
#check R552.weightedCircleFunctional_apply
#check R552.circleFunctional_eq_of_fourier
#check R552.reflected_factor_boundary_norm
#check R552.reflected_factor_disk_sq
#check R552.actual_disk_minimizer_no_interior_roots
#check R552.radialFactor_sq
#check R552.radialFactor_sq_expand
#check R552.radialFactor_nonzero
#check R552.radialFactor_hasDerivAt
#check R552.radialFactor_deriv_one
#check R552.radialFactor_deriv_abs_bound
#check R552.realRpow_measurable
#check R552.radialFactor_bound_uniform
#check R552.boundaryRootObjective_deriv
#check R552.interiorFactorSq_eq
#check R552.interiorFactor_rpow_deriv_one
#check R552.boundaryRootReplacement_eval
#check R552.boundaryRootReplacement_moment
#check R552.boundaryRootReplacement_degree
#check R552.boundaryRootRatio_deriv_pos
#check R552.actual_disk_minimizer_no_boundary_root
#check R552.actual_disk_minimizer_closed_rootfree
#check R552.literal_circle_main
#check R552.literal_disk_comparison
#check PalomarR552.theorem_1_1
#check PalomarR552.theorem_1_2
#check R552.actual_degree_two_log_derivative_pos
#check R552.actual_small_exponent_log_derivative_pos
#check R552.actual_large_exponent_log_derivative_pos
#check R552.actual_exponent_two_log_derivative_pos
#check R552.literal_degree_one_monotonicity
#check R552.literal_degree_one_counterexample
#check R552.smallForwardStrip
#check R552.smallForwardStrip_open
#check R552.smallForwardRootSet
#check R552.smallForwardRootSet_finite
#check R552.smallForwardRootSet_real
#check R552.smallForward_exists_gap
#check R552.smallForwardReflectedF_diff_off_roots
#check R552.smallForwardFullF
#check R552.smallForwardFullF_upper_eq
#check R552.smallForwardBoundaryF_bounds
#check R552.smallForward_endpoint_exp
#check R552.smallForwardReflectedF_locally_bounded_root
#check R552.smallForwardPhysical
#check R552.smallForwardPhysical_upper
#check R552.smallForwardPhysical_midline
#check R552.smallForwardPhysical_half
#check R552.smallForwardPhysical_domain
#check R552.smallForward_actual_range
#check R552.smallForward_actual_half
#check R552.smallForward_inverseL
#check R552.smallForwardSlope
#check R552.smallForwardH
#check R552.smallForwardH_re_nonpositive
#check R552.smallMiddleLowerG_diff
#check R552.smallMiddleLowerG_mono
#check R552.smallMiddleLowerG_zero
#check R552.smallFraction_atTop
#check R552.smallMiddleLowerG_atTop
#check R552.smallForward_top_integrable
#check R552.smallForward_top_bound
#check R552.smallForwardC_nonneg
#check R552.smallForwardA_mass_half
#check R552.smallForwardHalfStrip
#check R552.smallForwardHalfStrip_open
#check R552.smallForwardFullH
#check R552.smallForwardC
#check R552.smallForwardSlope_pos
#check R552.smallForwardFullH_analytic
#check R552.smallForwardFullH_upper_eq
#check R552.smallForwardFullH_conj
#check R552.smallForwardFullH_bottom_real
#check R552.smallForwardFullF_range
#check R552.smallForwardFullH_re_bounded
#check R552.smallForwardFullH_nonpositive
#check R552.smallForward_upper_asymptotic
#check R552.smallForwardFullF_differentiable
#check R552.smallForwardFullF_analytic
#check R552.smallForwardFullF_conj
#check R552.smallMiddleX
#check R552.smallMiddleB
#check R552.smallMiddleθ
#check R552.smallMiddleX_bounds
#check R552.smallMiddle_angle_bounds
#check R552.smallMiddleB_nonnegative
#check R552.smallMiddleθ_nonnegative
#check R552.smallMiddleH_deriv_bound
#check R552.smallForwardF_channel_eq
#check R552.smallForwardFullF_derivative
#check R552.smallMiddleChannel_velocity
#check R552.smallMiddleChannel_height
#check R552.smallExpF
#check R552.smallExpF_deriv
#check R552.smallExpF_zero
#check R552.smallExpF_tendsto
#check R552.smallFiniteExpWeight
#check R552.smallFiniteExpRate
#check R552.smallFiniteExpDeficit
#check R552.smallFiniteExpL
#check R552.smallFiniteExpLower
#check R552.smallFiniteExpWeight_pos
#check R552.smallFiniteExpRate_pos
#check R552.smallFiniteExpL_deriv
