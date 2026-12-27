module

public import Caloric.ActualBoundedStripGeometry
public import Caloric.ActualBoundedStripRemainder
public import Caloric.ActualBoundedStripCover
public import Caloric.ActualNestedSurvival
public import Caloric.ActualNestedCutCharge
public import Caloric.ActualTimeStripCharge
public import Caloric.ActualSourceOuterFaceForward
public import Caloric.ActualSourceOuterFaceReflection
public import Caloric.ActualBadScaleCoverInterface
public import Caloric.ActualBadScaleProductDimension
public import Caloric.ActualTimeCutDimension
public import Caloric.ActualWindowFailureMarkov
public import Caloric.ActualSourceTimeFaceImmediate
public import Caloric.ActualImmediateAffineTransfer
public import Caloric.ActualSourceSpatialImmediate
public import Caloric.ActualEssentialBoundary

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripBase
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripWidth
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripBase_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripBase_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripBase_width
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripWidth_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripWidth_le_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripBase_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripLower
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripUpper
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripInterval_width
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripInterval_noncentral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.SourceStripIndex
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripCoordinate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripCoordinate_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripLength
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripLength_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripAxis
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripShift
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripClosed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripOpen
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripClosed_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripOpen_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripOpen_sub_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceFullStripObstacle
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceCutStripObstacle
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceFullStripObstacle_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceCutStripObstacle_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceOpenBox
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceOpenBox_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedRemainder
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedDomain
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedRemainder_central
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceOpenBox_inner_exhaust
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceInnerBox_disjoint_tail
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripTruncate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceFiniteCutUnion
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceFiniteCutUnion_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceInnerBox_minus_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedRemainder_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedDomain_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedDomain_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedDomain_connected
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedDomain_subset_box
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceOuterFace
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceOuterFace_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_component_frontier_outside
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBox_closure_weak
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedDomain_frontier_closed_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceTimeStripSeam
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceTimeStripSeam_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceSpatialStrip_seam_miss
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedDomain_frontier_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalHitKernel_total_le_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPhysicalHitKernel_outside_dirac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualOpenCut
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualOpenCut_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualOpenCut_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualOpenCut_frontier_coord
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualOpenCut_ae_coord
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cut_survival_step
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cut_survival_geometric
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cut_terminal_face_null
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cut_survival_of_good_event
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cut_survival_from_strip
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_spatial_cut_charge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_time_strip_charge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceSignedCoordinate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceSignedCoordinate_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripMid
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripMid_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripMid_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripMid_lt_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceStripMid_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedDomain_active
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceSpatialStrip_mid_active
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_spatial_face_forward
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_terminal_time_face_forward
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_initial_time_face_forward
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceMirrorStrip
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceMirrorStrip_involutive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceMirrorStrip_length
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceMirrorStrip_shift
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceMirrorStrip_axis
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceMirrorStrip_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceMirrorStrip_obstacle
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedRemainder_timeReflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceTimeReflectHomeomorph
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBoundedDomain_timeReflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_all_outer_faces_forward
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_all_outer_faces_both
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_bad_plane_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceRho_product_power
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_bad_product_dim
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_bad_coordinate_dim
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_bad_countable_dim
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceRho_timecut_power
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_timecut_product_dim
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_timecuts_dim
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_delayed_failure_past_budget
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualWindowFailureBefore
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualWindowFailureBefore_zero
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualWindowFailureBefore_succ
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualWindowFailureBefore_past
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_window_failures_geometric
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_time_inward_immediate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_immediate_path_transport
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_immediate_translate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_immediate_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualParabolicNormalize_trajectory_both
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_immediate_scale
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_wiener_coordinate_negative_half
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_spatial_face_immediate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_time_outward_immediate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_outer_face_immediate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgPastSeen
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgFutureSeen
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgNormalBoundary
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgFutureApproach
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgSemiSingularBoundary
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgEssentialBoundary
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgSingularBoundary
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgPastSeen_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgFutureSeen_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgNormalBoundary_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgFutureApproach_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgEssentialBoundary_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.bgEssentialBoundary_of_future
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_exit_future_approach
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_caloric_essential_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_immediate_normal_boundary
