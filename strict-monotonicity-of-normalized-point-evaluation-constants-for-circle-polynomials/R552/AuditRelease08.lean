module
public import R552.ActualSmallAnglePrimitive
public import R552.ActualSmallComparisonBoundary
public import R552.ActualSmallComparisonFullL
public import R552.ActualSmallComparisonLowerFunctions
public import R552.ActualSmallExponentComplete
public import R552.ActualSmallExponentialPrimitive
public import R552.ActualSmallFiniteEnergyReceiver
public import R552.ActualSmallFiniteLowerBudget
public import R552.ActualSmallForwardBoundary
public import R552.ActualSmallForwardMassEven
public import R552.ActualSmallForwardMidData
public import R552.ActualSmallForwardMiddleBounds
public import R552.ActualSmallForwardPoisson
public import R552.ActualSmallForwardRectangle
public import R552.ActualSmallForwardReflectGap
public import R552.ActualSmallForwardSideData
public import R552.ActualSmallMiddleChord
public import R552.ActualSmallMiddleD3Budget
public import R552.ActualSmallMiddleEndpointLimits
public import R552.ActualSmallMiddleEnergy
public import R552.ActualSmallMiddleHorizontal
public import R552.ActualSmallMiddleNumerics
public import R552.ActualSmallRDeficit
public import R552.ActualSmallStripPoissonBoundary
public import R552.ActualSmallStripPoissonKernel
public import R552.ActualSmallStripPoissonMixture
public import R552.ActualSmallStripPoissonRow
public import R552.ActualSmallTanh
public import R552.ActualUniformOneFinite
public import R552.ActualUniformOneLower
@[expose] public section
noncomputable section

#check R552.smallFiniteExpL_deriv_le
#check R552.smallFiniteExpL_atZero
#check R552.smallFiniteExpL_atTop
#check R552.smallStripPoisson_param_continuous
#check R552.smallStripPoisson_derivative_param_continuous
#check R552.smallStripPoisson_norm_bound
#check R552.smallStripPoissonMixture
#check R552.smallStripPoissonMixtureD
#check R552.smallStripPoissonMixture_integrable
#check R552.smallStripPoissonMixture_deriv
#check R552.smallStripPoissonMixture_analytic
#check R552.smallStripPoissonMixture_re
#check R552.smallStripPoissonMixture_re_bound
#check R552.smallStripPoissonMixtureD_bounds
#check R552.smallStripPoissonKernel
#check R552.smallStripPoissonDerivative
#check R552.smallStripPoisson_den_ne
#check R552.smallStripPoisson_derivative
#check R552.smallStripPoisson_real_exp
#check R552.smallStripPoisson_den_normSq
#check R552.smallStripPoisson_den_pos
#check R552.smallStripPoisson_re
#check R552.smallStripPoisson_re_nonneg
#check R552.smallStripPoisson_derivative_norm
#check R552.smallStripPoisson_derivative_re_nonpos
#check R552.smallStripPoissonPrimitive
#check R552.smallStripPoissonPrimitive_deriv
#check R552.smallStripPoissonPrimitive_bound
#check R552.smallStripPoisson_re_continuous_param
#check R552.smallStripPoisson_interval
#check R552.smallStripPoisson_row
#check R552.smallStripPoisson_local_mass
#check R552.smallMiddleX_two
#check R552.smallMiddleB_two_capacity
#check R552.smallMiddleθ_two
#check R552.smallMiddleBθ_two_cases
#check R552.smallMiddleθ_small
#check R552.smallMiddleError_two
#check R552.smallForwardA
#check R552.smallForwardA_nonneg
#check R552.smallForwardA_even
#check R552.smallForwardH_continuousAt_upper
#check R552.smallForwardFullH_continuousAt_upper
#check R552.smallForwardA_continuousAt
#check R552.smallForwardA_measurable
#check R552.smallForwardA_bound
#check R552.smallForward_left_re_limit
#check R552.smallMiddleJ
#check R552.smallMiddleU_zero_limit
#check R552.smallMiddleU_atTop_limit
#check R552.smallMiddleJ_zero_limit
#check R552.smallMiddleJ_deriv
#check R552.smallMiddleJ_upper
#check R552.smallForwardA_mass
#check R552.smallMiddleZ
#check R552.smallMiddleU
#check R552.smallMiddleW
#check R552.smallMiddleU_deriv
#check R552.smallMiddleE_deriv_inequality
#check R552.smallMiddleY_deriv
#check R552.smallMiddleW_norm_bound
#check R552.smallForwardReflectedF
#check R552.smallForwardReflectedF_upper_derivative
#check R552.smallForwardReflectedF_upper_gap_diff
#check R552.smallForwardReflectedF_conj
#check R552.smallForwardReflectedF_gap_derivative
#check R552.uniformOneCosKernel
#check R552.uniformOneCosKernel_den
#check R552.uniformOneCosKernel_continuous
#check R552.uniformRadiusR_one_cos
#check R552.uniformOneR_rational_substitution
#check R552.uniformRadiusR_one_deficit
#check R552.smallMiddleLowerG
#check R552.smallMiddleLowerA
#check R552.smallMiddleLowerB
#check R552.smallMiddleSqrt2_bounds
#check R552.smallMiddleD3_fraction_deriv
#check R552.smallMiddleD3_fraction_mono
#check R552.smallMiddleLowerG_le_U
#check R552.smallMiddleD3_cubic
#check R552.smallMiddleLowerG_cubic
#check R552.smallMiddleChannel_horizontal
#check R552.smallForwardF_midline
#check R552.smallForwardH_midline_re
#check R552.smallForwardFullH_midline_re
#check R552.smallForward_upper_uniform
#check R552.smallTanh
#check R552.smallTanh_deriv
#check R552.smallTanh_zero
#check R552.smallTanh_range
#check R552.smallTanh_mono
#check R552.smallTanh_cubic
#check R552.smallTanh_half_formula
#check R552.comparisonChord_den_normSq
#check R552.comparisonChord_denom_pos
#check R552.actualComparisonChord_norm
#check R552.actualComparisonU_formula
#check R552.smallForward_rectangle_identity
#check R552.uniformOneFinite_lower
#check R552.smallMiddleN
#check R552.smallMiddleLowerBudget
#check R552.smallMiddleLowerBudget_large
#check R552.smallMiddleLowerBudget_two
#check R552.smallMiddleLowerBudget_strict
#check R552.smallForwardSlope_range
#check R552.smallMiddleB_capacity
#check R552.smallMiddle_angle_large
#check R552.smallMiddleB_large_bound
#check R552.smallMiddleθ_large_bound
#check R552.actual_middle_small_p_strict
#check R552.actual_small_exponent_log_derivative_pos
#check R552.smallFiniteEnergyReceiver
#check R552.smallAnglePrimitive
#check R552.smallAnglePrimitive_deriv
#check R552.smallAnglePrimitive_range
#check R552.smallAnglePrimitive_zero
#check R552.smallForwardGapInterval
#check R552.smallForwardAngle
#check R552.smallForwardBoundaryF
#check R552.smallForwardBoundaryF_eq
#check R552.smallForward_gap_scale
#check R552.smallForward_gap_angle_mem
#check R552.smallForward_boundary_gap
#check R552.smallForwardPhysical_boundary_limit
#check R552.smallForward_boundary_arc_eq
#check R552.smallForwardF_boundary_limit
#check R552.smallForwardBoundaryD
#check R552.smallForward_boundary_exp_eq
#check R552.smallForwardBoundaryD_complex
#check R552.smallForwardF_boundary_deriv_limit
#check R552.smallForwardFullH_deriv_interior
#check R552.smallForwardFullH_deriv_closed
#check R552.smallForwardFullH_im_height
#check R552.uniformHeightR_differentiable
#check R552.uniformHeightR_deriv_nonnegative
#check R552.smallFiniteExpDeficit_le_R
#check R552.smallFiniteExpL_physical_le
#check R552.smallForwardScale
#check R552.smallForwardScale_pos
#check R552.smallForwardScale_half
#check R552.smallForwardHnorm
#check R552.smallForwardAnorm
#check R552.smallForward_scale_half_mem
#check R552.smallForwardAnorm_mass
#check R552.smallForwardHnorm_analytic
#check R552.smallForwardHnorm_left
#check R552.smallForwardHnorm_right
#check R552.smallForward_poisson_re
#check R552.smallForwardHnorm_deriv_bound
#check R552.smallStripPoissonMixture_left
#check R552.smallStripPoissonMixture_right
#check R552.smallComparisonL_boundary_limit
#check R552.smallComparisonL_boundary_deriv_limit
#check R552.smallComparisonRight
#check R552.smallComparisonRight_real
#check R552.smallComparisonRight_conj
#check R552.smallComparisonRight_upper
#check R552.smallComparisonRight_open
#check R552.smallComparisonFullL_differentiable
#check R552.smallComparisonFullL_analytic
