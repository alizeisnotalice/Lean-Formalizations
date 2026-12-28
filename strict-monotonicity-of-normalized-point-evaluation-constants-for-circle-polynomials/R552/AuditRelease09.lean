module
public import R552.ActualAnalyticStripMinimum
public import R552.ActualArgmaxContinuity
public import R552.ActualBoundaryRootRatio
public import R552.ActualCapacityCutBudget
public import R552.ActualCircleCauchy
public import R552.ActualCircleEnvelope
public import R552.ActualCircleExtremal
public import R552.ActualCircleFinal
public import R552.ActualCircleGeometry
public import R552.ActualCircleMomentIdentity
public import R552.ActualCirclePolynomial
public import R552.ActualDegreeTwoArcsine
public import R552.ActualDegreeTwoBase
public import R552.ActualDegreeTwoEntropy
public import R552.ActualDegreeTwoFinal
public import R552.ActualDegreeTwoGeometry
public import R552.ActualDegreeTwoIBP
public import R552.ActualDegreeTwoMoments
public import R552.ActualDegreeTwoParameter
public import R552.ActualDegreeTwoStationarity
public import R552.ActualSmallComparisonLocal
public import R552.ActualSmallComparisonPotential
public import R552.ActualSmallComparisonReflectGap
public import R552.ActualSmallComparisonReflectRoots
public import R552.ActualSmallComparisonSeam
public import R552.ActualSmallComparisonSign
public import R552.ActualSmallComparisonSupport
public import R552.ActualSmallSupportMinimum
@[expose] public section
noncomputable section

#check R552.smallComparison_offset_sum
#check R552.smallComparison_local_domain
#check R552.smallComparison_local_range
#check R552.smallComparison_gap_bounds
#check R552.smallComparison_exists_gap
#check R552.smallComparison_vertical_limit
#check R552.smallComparison_eventually_right
#check R552.smallComparison_eventually_domain
#check R552.smallComparisonReflectX
#check R552.smallComparisonPotential
#check R552.smallComparisonReflectX_conj
#check R552.smallComparisonFullL_conj_re
#check R552.smallComparisonPotential_conj
#check R552.smallComparisonReflectX_upper
#check R552.smallComparisonReflectX_range
#check R552.smallComparisonReflectX_right
#check R552.smallComparisonFullL_range
#check R552.smallComparisonPotential_lower
#check R552.smallComparisonPotential_right_eq
#check R552.smallComparisonRight_half_equiv
#check R552.smallComparisonReflectedL_upper_derivative
#check R552.smallComparisonReflectedL_upper_gap_diff
#check R552.smallComparisonReflectedL_gap_derivative
#check R552.smallComparisonReflectedL_diff_off_roots
#check R552.smallComparisonReflectedL_locally_bounded_root
#check R552.smallComparison_actual_midline
#check R552.smallComparison_actual_half_range
#check R552.smallComparison_L_mid_reflect
#check R552.smallComparison_offset_half_lt
#check R552.smallComparison_L_midline
#check R552.smallComparison_uniform_inverse_seam
#check R552.smallComparisonPhysicalR
#check R552.smallComparisonPhysicalR_seam
#check R552.smallComparisonPhysicalR_seam_deriv
#check R552.smallComparisonPhysicalR_local_nonpos
#check R552.smallComparisonRight_midline
#check R552.smallComparisonFullL_midline
#check R552.smallComparisonPotential_right_boundary
#check R552.smallComparisonPotential_left_boundary
#check R552.smallComparisonPotential_boundary_liminf
#check R552.smallComparisonPotential_nonnegative
#check R552.analyticAt_conj_comp_conj
#check R552.realAnalyticUpperSupport_conj
#check R552.smallComparisonPotential_right_local
#check R552.smallComparisonPotential_upper_local
#check R552.smallComparisonPotential_local
#check R552.RealAnalyticUpperSupport
#check R552.real_analytic_local_min_eq
#check R552.real_support_strict_min_impossible
#check R552.real_support_minimum_bounded
#check R552.realSupport_strip_minimum
#check R552.degreeTwoWeight_affine
#check R552.degreeTwo_circle_arcsine
#check R552.degreeTwoWeight_intervalIntegrable
#check R552.degreeTwo_integrable
#check R552.degreeTwo_arc_cos
#check R552.degreeTwo_J_at_two
#check R552.degreeTwoSigned_strictMono
#check R552.degreeTwo_reflect_density
#check R552.degreeTwo_log_half_bound
#check R552.degreeTwoEnt_cont
#check R552.degreeTwo_pos_entropy
#check R552.degreeTwo_neg_entropy
#check R552.degreeTwo_total_entropy
#check R552.actual_degree_two_log_derivative_pos
#check R552.degreeTwoCoeff_normalized
#check R552.degreeTwoCoeff_eval
#check R552.degreeTwoCoeff_boundary_norm
#check R552.degreeTwo_extremizer_form
#check R552.degreeTwo_extremizer_parameter_pos
#check R552.degreeTwoR_eq_weight
#check R552.degreeTwoR_deriv
#check R552.degreeTwo_positive_integrable
#check R552.degreeTwoR_continuousOn
#check R552.degreeTwo_IBP_first
#check R552.degreeTwo_IBP_second
#check R552.degreeTwoH_cont
#check R552.degreeTwoM_cont
#check R552.degreeTwoB_cont
#check R552.degreeTwoM_eq_xH
#check R552.degreeTwoJ_pos_eq_H
#check R552.degreeTwoHInt_pos
#check R552.degreeTwo_weight_nonneg
#check R552.degreeTwo_M_bound
#check R552.degreeTwo_B_bound
#check R552.degreeTwo_J_base_pos
#check R552.degreeTwo_parameter_ge
#check R552.degreeTwoSlope_eval
#check R552.degreeTwoSigned_continuous
#check R552.degreeTwoJ_continuous
#check R552.degreeTwo_stationarity
#check R552.verticalStrip
#check R552.stripBarrier
#check R552.StrictExponent
#check R552.strictToPositive
#check R552.strictToPositive_continuous
#check R552.normalizedExtremizer
#check R552.normalizedExtremizer_spec
#check R552.argmaxGraph
#check R552.normalizeOnValue
#check R552.argmaxGraph_closed
#check R552.argmax_eval_nonzero
#check R552.argmax_normalize_eq
#check R552.normalizedExtremizer_continuous
#check R552.toothBoundaryRootRatio
#check R552.actual_capacity_cut_finite
#check R552.actual_capacity_cut_limit
#check R552.normalizedExtremalWeight
#check R552.toothWeight
#check R552.diskToothHerglotz
#check R552.diskToothG
#check R552.coeffMoment_slope_exists
#check R552.normalizedExtremizer_minimum
#check R552.UnitCoefficients
#check R552.PositiveExponent
#check R552.coeffRatio
#check R552.unitCoefficients_eq_sphere
#check R552.unitCoefficients_compactSpace
#check R552.oneCoeff
#check R552.oneCoeff_norm
#check R552.oneCoeff_eval
#check R552.unitCoefficients_nonempty
#check R552.oneCoeff_moment
#check R552.normalizeCoeff
#check R552.normalizeCoeff_ratio
#check R552.unitCoeff_ne_zero
#check R552.coeffRatio_joint_continuous
#check R552.pointEvaluation_eq_range
#check R552.pointEvaluation_ge_one
#check R552.pointEvaluation_pos
#check R552.pointMinimum
#check R552.actual_circle_log_derivative_pos
#check R552.literal_circle_normalized_derivative
#check R552.literal_circle_normalized_antitone
#check R552.circle_toCircle_real
#check R552.actual_circle_single_point_ae
#check R552.actual_circle_ae_ne
#check R552.sineVariationPoly
#check R552.angularPower
#check R552.CirclePoint
#check R552.circlePeriod_positive
#check R552.circleProbability
#check R552.circleProbability_isProbabilityMeasure
#check R552.CircleCoeff
#check R552.coeffPolynomial
#check R552.coeffEval
#check R552.coeffPolynomial_degree
#check R552.coeffPolynomial_coeff
#check R552.coeffPolynomial_eq_zero
#check R552.coeffPolynomial_recover
#check R552.coeffPolynomial_eval
#check R552.coeffEval_continuous
#check R552.coeffEval_smul
#check R552.coeffBoundary
#check R552.coeffBoundary_continuous
#check R552.coeffMoment
#check R552.coeffMoment_eq_boundaryMoment
#check R552.coeffMoment_nonneg
#check R552.coeffMoment_smul
#check R552.pointEvaluation
