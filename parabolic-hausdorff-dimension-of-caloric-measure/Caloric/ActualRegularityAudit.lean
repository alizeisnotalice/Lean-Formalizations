module

public import Caloric.ActualBrownianGerm
public import Caloric.ActualPositivePastHit
public import Caloric.ActualImmediateReturn
public import Caloric.ActualPositiveAnchorHit
public import Caloric.ActualGoodScaleReturn
public import Caloric.ActualBadScaleCount
public import Caloric.ActualGeometricCoverDimension
public import Caloric.ActualBadScaleDimension
public import Caloric.ActualFreeHeatContinuous
public import Caloric.ActualDelayedHitDensity
public import Caloric.ActualRegularExitTime
public import Caloric.ActualRegularExitConcentration
public import Caloric.ActualRegularBoundaryLimit
public import Caloric.ActualLocalImmediateTransfer
public import Caloric.ActualTransverseDimCover

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGerm_shift_restrict_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGerm_shift_limit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBrownian_germ_zero_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.IntervalClock
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.intervalPastEmbed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastIntervalHitEvent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastIntervalHitEvent_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pastIntervalHitEvent_iff_hit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualHorizon
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualHorizon_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualHorizon_small
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualHorizon_antitone
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPositiveHit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualImmediateReturn
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPositiveHit_past
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualPositiveHit_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualImmediateReturn_past
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualImmediateReturn_inter
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualImmediateReturn_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualImmediateReturn_of_small_hits
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_scaled_anchor_positive_hit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGoodScale
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualGoodScale_old_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.anchorRad_add
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_good_scale_positive_hit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_good_scales_immediate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.onsetBad
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.badTimeStage
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.retainedOnsets
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.badTimeStage_antitone
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.retainedOnsets_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.separated_real_bounded_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.separated_onset_range
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.retainedOnsets_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.newOnsetCandidates
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.newOnsetCandidates_card
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.retainedOnsets_succ_subset
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.retainedOnsets_succ_card
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.retainedOnsets_growth
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_geometric_cover_dim
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGoodHorizon
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.source_anchorRad_sq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGoodHorizon_antitone
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGoodHorizon_width
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualOrientedOnsets
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualOrientedTime
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_oriented_onset_sep
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_good_scale_iff_not_bad
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.allBadTimes
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.allBadTimes_stage
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceRho_critical_power
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceBadCarrier
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_source_bad_plane_dim
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.heatKernel_continuousAt_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualHeatDensity
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualHeatDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualHeatDensity_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualFreeHeat_fatou
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualFutureHitProb
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualFutureHitProb_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualFutureHitProb_le_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_delayed_hit_density
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_delayed_hit_le_exit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCompactLagHit
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCompactLagHit_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCompactLagHit_delayed_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRegular_has_early_test
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.alignedLag
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.alignedLag_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.alignedLag_at_start
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.alignedLag_clock
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_regular_exit_liminf
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.trajectory_start_dist
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_ball_no_exit_high
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_regular_exit_ball_liminf
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_regular_exit_ball_tendsto
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_regular_boundary_test
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_immediate_coordinate_lift
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_immediate_local_transfer
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualBoundedTransverse
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGridDenom
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTransverseGridIndex
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualTransverseGridPoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.sourceGridDenom_inv
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_transverse_grid_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_transverse_grid_card
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCoordinateMerge_lipschitz
