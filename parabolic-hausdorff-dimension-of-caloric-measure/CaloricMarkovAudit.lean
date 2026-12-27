module

public import Caloric.ActualDeterministicMarkov
public import Caloric.ActualMarkovTests
public import Caloric.ActualExitGrid
public import Caloric.ActualStoppedMarkov
public import Caloric.ActualSurvivingHeat
public import Caloric.ActualSurvivalDensity

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.indepFun_regroup_actual
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.realPathShift_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.spatialPathShift_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarPath_shift
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.wienerLaw_shift
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.coordIncrement_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_increment_indep_past
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_increment_heatLaw
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatTest_norm_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatTest_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatTest_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalIncrement_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalIncrement_indep_past
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalIncrement_map_wiener
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastLast_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastLast_coordPast
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.deterministic_markov_heatTest
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastRestriction_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastRestriction_coordPast
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridTime_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridTime_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridTime_strictMono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridTime_end
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridTime_lt_end
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridCell_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridCell_past
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridCovered_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridCell_disjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridCovered_eq_union
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridIndex_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridApprox_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridApprox_on_cell
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridCovered_subset_strict
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridCovered_eventually
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridApprox_error
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitGridApprox_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.physicalPos_variable_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitNNReal_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitHeatTest_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitHeatTest_norm_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitHeatTest_tendsto_of_time_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_exitGrid_markov
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_stopped_markov_strict
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.elapsedExitPoint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.elapsedCoordinate_isometry
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.elapsedExitPoint_eq_coordinate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.elapsedExitMeasure_eq_map
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitBefore_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.mixedAfterExit_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitedPositionLaw_eq_mix
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitConvolution_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitConvolution_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatLag_density_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitedPositionLaw_eq_convolution
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_posTime_continuousAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatWeight_posTime_continuousAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatWeight_lowerSemicontinuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitConvolution_lowerSemicontinuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatWeight_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitConvolution_ae_le_heatWeight
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.survivalPositionLaw_eq_density
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exitConvolution_le_heatWeight
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.survivingHeatReal_bounds

-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.survivingHeatReal_usc
