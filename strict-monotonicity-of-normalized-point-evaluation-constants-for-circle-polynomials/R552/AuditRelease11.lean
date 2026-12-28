module
public import R552.ActualSmallExponentCutGeometry
public import R552.ActualStripTwoCornerUniqueness
public import R552.ActualStripWindowIntegrability
public import R552.ActualStripWindowKernel
public import R552.ActualToothAngleInverse
public import R552.ActualToothAngularDerivative
public import R552.ActualToothArcTrace
public import R552.ActualToothBoundaryDerivative
public import R552.ActualToothBoundaryExtension
public import R552.ActualToothBoundaryLimit
public import R552.ActualToothCauchyAlgebra
public import R552.ActualToothChordAngles
public import R552.ActualToothConformalDerivative
public import R552.ActualToothDomain
public import R552.ActualToothGapBoundary
public import R552.ActualToothHarmonicQ
public import R552.ActualToothHeightFactor
public import R552.ActualToothIntegrationByParts
public import R552.ActualToothMapGrowth
public import R552.ActualToothMapInverse
public import R552.ActualToothMapOpen
public import R552.ActualToothODE
public import R552.ActualToothRadialODELimit
public import R552.ActualToothReflectionCompare
public import R552.ActualToothReflectionGeometry
public import R552.ActualToothRootDerivative
public import R552.ActualToothSingularCoefficient
public import R552.ActualUniformAngle
public import R552.ActualUniformAngleInverse
public import R552.ActualUniformArc
public import R552.ActualUniformArcDerivative
public import R552.ActualUniformBoundary
public import R552.ActualUniformConformal
public import R552.ActualUniformDomain
public import R552.ActualUniformFullRatio
public import R552.ActualUniformGrowth
public import R552.ActualUniformHerglotzODE
public import R552.ActualUniformInverse
public import R552.ActualUniformModel
public import R552.ActualUniformRadialRatio
public import R552.ActualUniformRatioODE
public import R552.Circle
public import R552.CircleCounterexample
public import R552.CircleMean
public import R552.Disk
public import R552.Monotonicity
public import R552.Theorem
public import Solution
@[expose] public section
noncomputable section

#check R552.capacityCut_left_right_bounds
#check R552.capacityCut_physical_endpoint
#check R552.capacityCut_physical_range
#check R552.capacityCut_width
#check R552.capacityCut_total
#check R552.stripCornerBarrier
#check R552.actualStripMixture
#check R552.actualStripMixtureDerivative
#check R552.comparisonHalfStrip
#check R552.stripWindowRaw
#check R552.stripWindowKernel
#check R552.stripWindowPrimitive
#check R552.toothAngleInterval
#check R552.toothGapInterval
#check R552.actualToothAngleInverse
#check R552.toothAngularCoeff
#check R552.angularToothValue
#check R552.angularToothDerivative
#check R552.toothCenter
#check R552.toothBoundaryAngle
#check R552.actualToothMapExtended
#check R552.toothBoundaryValue
#check R552.radialParameters
#check R552.toothKernel
#check R552.rootsBefore
#check R552.upperHalfPlane
#check R552.periodicExp
#check R552.periodicRootLog
#check R552.periodicToothPrimitive
#check R552.closedTooth
#check R552.toothBelow
#check R552.actualToothDomain
#check R552.toothGap
#check R552.toothBoundaryMap
#check R552.stripCayley
#check R552.stripTan
#check R552.toothQLog
#check R552.toothQ
#check R552.toothHeightRatio
#check R552.actualToothMap_im'
#check R552.toothKernelDerivative
#check R552.angularKernel
#check R552.toothSlope
#check R552.actualToothInverse
#check R552.toothPeriod
#check R552.toothArc
#check R552.actual_periodic_G_upper
#check R552.toothRootRatioLimit
#check R552.toothComparisonDomain
#check R552.toothComparisonAnalytic
#check R552.toothReflection
#check R552.toothBoundaryDerivative
#check R552.toothRootOrder
#check R552.toothRegularCoeff
#check R552.toothRootRatio
#check R552.uniformBoundaryRootRatio
#check R552.uniformBoundaryAngle
#check R552.uniformAngleInverse
#check R552.uniformBoundaryMap
#check R552.uniformToothMapExtended
#check R552.uniformBoundaryValue
#check R552.uniformToothMap
#check R552.uniformToothDomain
#check R552.uniformRootRatioForcing
#check R552.uniformSlope
#check R552.uniformOffset
#check R552.uniformPeriod
#check R552.uniformD
#check R552.uniformHeightRatio
#check R552.uniformComplexWeight
#check R552.uniformHerglotz
#check R552.uniformAngularValue
#check R552.uniformAngularDerivative
#check R552.uniformToothInverse
#check R552.uniformChord
#check R552.uniformWeight
#check R552.uniformMoment
#check R552.uniformPoisson
#check R552.uniformRadiusR
#check R552.uniformHeightR
#check R552.uniformBoundaryDerivative
#check R552.uniformForcing
#check R552.uniformRegularCoeff
#check R552.uniformRootRatio
#check R552.uniformRootRatioLimit
#check R552.degreeOneValue
#check R552.degreeOneExtremizer
#check R552.degreeOne_energy_lower
#check R552.degreeOne_circle_energy_lower
#check R552.degreeOneExtremizer_value
#check R552.degreeOneExtremizer_energy
#check R552.degreeOneExtremizer_circle_energy
#check R552.degreeOne_pTwo_sharp
#check R552.cosineCircleMean_one
#check R552.cosineCircleMean_tendsto_zero
#check R552.linearCircleConstant_one
#check R552.normalizedLinearCircleConstant
#check R552.normalizedLinearCircleConstant_tendsto_zero
#check R552.linearCircleConstant_counterexample
#check R552.linearCirclePolynomial
#check R552.linearCircleMean
#check R552.cosineCircleMean
#check R552.linearCirclePolynomial_rotated_re
#check R552.linearCircleMean_lower
#check R552.linearCircleMean_half
#check R552.cosineCircleMean_pos
#check R552.linearCircleMean_eval_bound
#check R552.linearCircleSupPower
#check R552.linearCircleConstant
#check R552.linearCircleConstant_eq_inv_mean
#check R552.CircleL2
#check R552.circlePolynomial
#check R552.coefficientEnergy
#check R552.circlePolynomial_parseval
#check R552.boundaryValues
#check R552.boundaryEnergy
#check R552.evaluationKernel
#check R552.polynomial_eval_sq_le
#check R552.evaluationExtremizer
#check R552.evaluationExtremizer_degree
#check R552.evaluationExtremizer_ne_zero
#check R552.evaluationExtremizer_energy
#check R552.evaluationExtremizer_eval
#check R552.evaluationExtremizer_attains
#check R552.boundaryEnergy_pos
#check R552.pointEvaluationTwo
#check R552.pointEvaluationTwo_eq_kernel
#check R552.disk_pointEvaluationTwo
#check R552.circle_pointEvaluationTwo
#check R552.boundaryMoment
#check R552.boundaryMoment_two
#check R552.circleEvaluation
#check R552.denominator
#check R552.normalized
#check R552.hasDerivAt_denominator
#check R552.hasDerivAt_normalized
#check R552.normalized_deriv_neg
#check R552.strictAntiOn_normalized_of_deriv_condition
#check R552.normalized_at_two
#check R552.one_lt_normalized_of_lt_two
#check R552.normalized_lt_one_of_two_lt
#check R552.normalizedCircleEvaluation
#check R552.normalizedCircleEvaluation_two
#check R552.normalizedCircleEvaluation_comparison
#check PalomarR552.circleMoment
#check PalomarR552.circleEvaluation
#check PalomarR552.pointEvaluation
#check PalomarR552.normalizedCircleEvaluation
