module

public import Caloric.ActualCountableObstacleExit
public import Caloric.ActualBlockTranslation
public import Caloric.ActualPeriodicBlockGeometry
public import Caloric.ActualPeriodicGaugeTransfer
public import Caloric.ActualSourceGauge
public import Caloric.ActualSourceGaugeDimension
public import Caloric.ActualCoordinateLiftGeometry
public import Caloric.ActualCoordinateLiftHit
public import Caloric.ActualCoordinateGaugeLift
public import Caloric.ActualPeriodicCoordinateGauge
public import Caloric.ActualCoordinateHeatLift

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.finiteExitTarget
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.caloricMeasure_finiteExitTarget
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.finiteExitTarget_iUnion_subset
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_countable_obstacle_exit_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_countable_obstacle_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_countable_obstacle_null_from_exterior
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTranslate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTranslate_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTranslate_inverse
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTranslate_inverse'
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTranslate_isometry
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockReflect_isometry
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTranslate_image
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTranslate_trajectory
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTranslate_exitTime
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTranslate_caloric
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBlockTranslate_obstacle_caloric
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualPeriodicIndex
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicBase
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicTranslation
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicCopy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicObstacle
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicObstacle_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicBase_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicCopy_compact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicBase_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicCopy_locallyFinite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicObstacle_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicObstacle_timeReflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGaugeHausdorff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGaugeHausdorff_isometry_image
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGaugeHausdorff_isometry_preimage
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGauge_map_preserves_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicBase_caloric_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicCopy_caloric_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicObstacle_caloric_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeReal
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeCost
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeHausdorff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeCost_ofReal
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeReal_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeReal_scale_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeReal_double_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeReal_small_power
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeReal_tendsto_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceGauge_ball_domination
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceGauge_ball_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGauge_dilation_comap_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeCost_dilation_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceGauge_dilation_image_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeCost_small_power
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceGauge_power_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSourceGauge_lower_dimension
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateProject
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateDrop
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateMerge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateProject_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateDrop_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateMerge_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateProject_merge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateDrop_merge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateMerge_split
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSinglePath
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSinglePath_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSinglePath_wiener_map
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSplitPath
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSplitPath_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSplitPath_wiener_map
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateProject_trajectory
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateDrop_trajectory
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinate_exitTime
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinate_exitPoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateLiftMeasure
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateLift_caloric_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinate_hitBy_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateProject_dist_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTransverseBox
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTransverseBox_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTransverseBox_volume
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateMerge_ball_subset
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateLift_ball_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGaugeReal_product
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateLift_gauge_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateLift_exhausted_gauge_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGauge_exhaustion_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateLift_caloric_exhausted_gauge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGauge_map_ball_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGauge_map_ac_of_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicCopyMap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicCopyMap_image
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicCopyMap_isometry
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicCopyMap_surjective
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicCopy_reference_transport
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPeriodicCoordinate_caloric_gauge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateHeatWeight
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateHeatWeight_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateHeatLift
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateHeatLift_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateHeatLift_ac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinate_abs_elapsed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateHeatLift_eq_caloric
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateHeatLift_mass
