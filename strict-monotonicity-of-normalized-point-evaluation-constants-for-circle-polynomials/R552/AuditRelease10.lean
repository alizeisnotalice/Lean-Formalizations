module
public import R552.ActualCirclePolynomial
public import R552.ActualCircleRootFactors
public import R552.ActualCircleRootProduct
public import R552.ActualCircleRootVariations
public import R552.ActualCircleRotation
public import R552.ActualCircleStrictConvex
public import R552.ActualCircleSymmetry
public import R552.ActualCircleVariation
public import R552.ActualComparisonAsymptotic
public import R552.ActualComparisonBoundary
public import R552.ActualComparisonBoundaryDerivative
public import R552.ActualComparisonChannel
public import R552.ActualComparisonClosedSector
public import R552.ActualComparisonExponentTwo
public import R552.ActualComparisonFullL
public import R552.ActualComparisonFullStripData
public import R552.ActualComparisonMaps
public import R552.ActualComparisonPathDerivative
public import R552.ActualComparisonReflectGap
public import R552.ActualComparisonReflectRoots
public import R552.ActualComparisonSeam
public import R552.ActualComparisonSeamMass
public import R552.ActualComplexStationarity
public import R552.ActualConformalRectangleEnergy
public import R552.ActualConformalRectangleMeasure
public import R552.ActualCosineLogSlope
public import R552.ActualCosineRecurrence
public import R552.ActualDegreeOneCrosswalk
public import R552.ActualDegreeOneMonotone
public import R552.ActualDegreeTwoEntropy
public import R552.ActualDegreeTwoGeometry
public import R552.ActualDegreeTwoIBP
public import R552.ActualDegreeTwoMoments
public import R552.ActualDegreeTwoStationarity
public import R552.ActualExponentDerivative
public import R552.ActualExponentTwoComplete
public import R552.ActualHerglotzBoundaryRegularization
public import R552.ActualHerglotzConstant
public import R552.ActualInteriorLogPotential
public import R552.ActualLargeExponentSector
public import R552.ActualLogPotentialBoundary
public import R552.ActualLogPotentialTrace
public import R552.ActualNormalizedToothMap
public import R552.ActualOrderedToothNodes
public import R552.ActualPowerVariationCore
public import R552.ActualRootAngles
public import R552.ActualRootArcControl
public import R552.ActualRootArcGeometry
public import R552.ActualRootCauchyStationarity
public import R552.ActualRootEntropy
public import R552.ActualRootPotentialOrder
public import R552.ActualRootPotentialSymmetry
public import R552.ActualSmallExponentCutGeometry
@[expose] public section
noncomputable section

#check R552.pointEvaluation_two
#check R552.reverseConjCoeff_eval_nonzero
#check R552.normalizedExtremizer_reverseConj
#check R552.two_distinct_root_factor
#check R552.reciprocal_distinct_of_nonunit
#check R552.extremalPolynomial
#check R552.extremalPolynomial_one
#check R552.extremalPolynomial_ne_zero
#check R552.unit_pair_factor
#check R552.unit_one_square
#check R552.real_inner_common_factor
#check R552.rotateCoeff
#check R552.rotateCoeff_eval
#check R552.rotateCoeff_nonzero
#check R552.rotateCoeff_moment
#check R552.circleEvaluation_continuousOn
#check R552.circleEvaluation_positive
#check R552.circleMinimum
#check R552.circleMinimum_attained
#check R552.midpointCoeff
#check R552.coeffEval_midpoint
#check R552.norm_power_midpoint_le
#check R552.norm_power_midpoint_lt
#check R552.coeffBoundary_distinct
#check R552.coeffMoment_midpoint_lt
#check R552.conjCoeff
#check R552.reverseConjCoeff
#check R552.conjCoeff_eval
#check R552.conjCoeff_eval_one
#check R552.conjCoeff_moment
#check R552.reverseConjCoeff_eval
#check R552.reverseConjCoeff_eval_one
#check R552.reverseConjCoeff_moment
#check R552.coeffEval_add
#check R552.powerVariation_continuous
#check R552.coeffMoment_variation
#check R552.actualToothCorrection
#check R552.uniformToothCorrection
#check R552.actualComparisonBoundaryL
#check R552.actualComparisonBoundaryU
#check R552.actualComparisonBoundaryD
#check R552.actualChannelX
#check R552.actualUniformChannel
#check R552.actualComparisonChannel
#check R552.actualComparisonCorrection
#check R552.actualComparisonL_two_seam
#check R552.actualComparisonC_two
#check R552.actualComparisonLambda_two
#check R552.actualComparisonTwo_positive_edge
#check R552.actualComparisonTwo_edge
#check R552.actualComparisonTwo_displacement_zero
#check R552.actualComparisonTwo_correction_zero
#check R552.actualComparisonFullStrip
#check R552.actualComparisonDisplacement
#check R552.actualComparisonL
#check R552.actualComparisonF
#check R552.actualComparisonLambda
#check R552.actualComparisonC
#check R552.actualChannelVelocity
#check R552.actualComparisonChord
#check R552.actualComparisonU
#check R552.actualComparisonEnergyPath
#check R552.actualComparisonReflectedL
#check R552.actualComparisonRootSet
#check R552.actualComparisonFullL
#check R552.actualComparisonXi
#check R552.actualSeamXi0
#check R552.complexVariation
#check R552.complexVariation_re
#check R552.complexVariation_im
#check R552.complexVariation_continuous
#check R552.complexVariation_eq_ratio
#check R552.actual_complex_vertical_derivative
#check R552.actual_complex_vertical_FTC
#check R552.actual_conformal_rectangle_realDerivative_lower
#check R552.actual_conformal_rectangle_energy_lower
#check R552.complexRectangle
#check R552.complexRectangle_eq_image
#check R552.complexRectangle_compact
#check R552.complexRectangle_measurable
#check R552.complexRectangle_volume
#check R552.complexRectangle_realVolume
#check R552.complexRectangle_integral
#check R552.complex_derivative_real_det
#check R552.actual_conformal_area
#check R552.actual_conformal_area_integral
#check R552.cosineLogSlope
#check R552.cosineEntropy_nonpos
#check R552.cosineLogSlope_nonneg
#check R552.cosineEntropy_recurrence
#check R552.cosineLogSlope_recurrence
#check R552.entropy_upper_point
#check R552.cosineLogSlope_small
#check R552.exactSlopeIntegral
#check R552.exactSlopeIntegral_recurrence
#check R552.exactSlopeIntegral_bounds
#check R552.cosineEntropy
#check R552.coeffBoundary_degreeOne
#check R552.coeffMoment_degreeOne
#check R552.circleEvaluation_degreeOne
#check R552.exactSlopeIntegral_strict_upper
#check R552.degree_one_strict_denominator_deriv
#check R552.degreeTwoEnt
#check R552.degreeTwoCoeff
#check R552.degreeTwoValue
#check R552.degreeTwoWeight
#check R552.degreeTwoR
#check R552.degreeTwoH
#check R552.degreeTwoM
#check R552.degreeTwoHInt
#check R552.degreeTwoBInt
#check R552.degreeTwoMInt
#check R552.degreeTwoSigned
#check R552.degreeTwoJ
#check R552.degreeTwoSlope
#check R552.powerEntropy
#check R552.powerEntropy_small_bound
#check R552.hasDerivAt_power
#check R552.coeffEntropy
#check R552.coeffEntropy_joint_continuous
#check R552.actualComparisonTwo_correction_zero_closed
#check R552.actualComparisonTwo_middle_angle
#check R552.actualComparisonTwo_chord_pos
#check R552.actualComparisonTwo_middle_energy_derivative_pos
#check R552.radialHerglotzRegularized
#check R552.radialParameterSet
#check R552.constantHerglotz
#check R552.actualDiskLogPotential
#check R552.FourthCone
#check R552.StrictFourthCone
#check R552.radialLogIntegral
#check R552.actualAngularLogPotential
#check R552.actualBoundaryPotential
#check R552.toothDenominatorProduct
#check R552.toothNormalization
#check R552.actualToothMap
#check R552.toothEffectiveMagnitude
#check R552.toothRootAngles
#check R552.toothNodes
#check R552.toothNode
#check R552.powerVariation
#check R552.rootAngle
#check R552.toothRootRatioForcing
#check R552.rootApproachArc
#check R552.rootCauchyDensity
#check R552.extremalDensity
#check R552.extremalLogRootPotential
#check R552.actualToothPotential
#check R552.actualToothNormalFactor
#check R552.actual_middle_node
#check R552.CapacityCutIndex
#check R552.capacityCutQ
#check R552.capacityCutA
#check R552.capacityCutB
#check R552.capacityCutShift
#check R552.capacityCutL
#check R552.capacityCutR
#check R552.capacityCutPhysical
#check R552.capacityCutQ_gt_one
#check R552.capacityCutA_lt_B
