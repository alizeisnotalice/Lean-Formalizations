module

public import Caloric.ActualOrderedStaticPieces
public import Caloric.ActualCanonicalAlignment
public import Caloric.ActualCanonicalSideLaw
public import Caloric.ActualCanonicalSideComparison
public import Caloric.ActualCanonicalFullComparison
public import Caloric.ActualCantorStaticAttemptTV
public import Caloric.ActualRenewalAttemptKernel
public import Caloric.ActualRenewalAttemptMark
public import Caloric.ActualMatchedRenewalKernels
public import Caloric.ActualMatchedRenewalProjection
public import Caloric.ActualMatchedRenewalSupport
public import Caloric.ActualMatchedRenewalSeries

@[expose] public section


/-! Direct named standard-axiom audit of actual static marked comparison and true matched physical renewal series. -/
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.hull
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.gap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.gap_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.gap_disjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.min_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.max_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.between_not_mem
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.gapLaw
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.hullResidual
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.hullResidual_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.actual_array_gap_bind
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.ActualOrderedContactArray.actual_array_marked_output
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualOrderedCompactArray
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualOrderedPointArray
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentDomain
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentActive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentDiscard
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentShift
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentBands
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentDomain_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentActive_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentDiscard_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentDomain_sub_active
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentActive_sub_gap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentDomain_disjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentDiscard_disjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentDiscard_sub_bands
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentShift_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentDiscard_mass_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAlignmentDomain_mass_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalCompactActive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalCompactActive_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalCompactActive_sub_gap
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalCompactActive_disjoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalCompactActive_mass_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalCompactSide
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalPointSide
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalPointSide_mass_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalPointSide_split
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalCompactActive_translate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalCompactActive_Gaussian_aligned
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.canonicalAligned_Gaussian_mass_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_canonical_gap_ratio
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_canonical_side_common_tv
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_canonical_side_common_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_compact_array_gap_sides
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_point_array_gap_sides
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_canonical_hull_sub_bands
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_point_hull_sub_bands
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_tv_add_excess
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_canonical_full_tv
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_canonical_full_constant
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCanonicalPoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCanonicalPointArray
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCanonicalPointArray_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCanonicalPoint_coord
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualCanonicalPoint_mem
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_ordered_pointCarrier_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_canonical_band_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cantor_static_attempt_tv
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_renewalStateStatic_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRenewalAttemptKernel
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRenewalAttemptKernel_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRenewalAttemptKernel_ae_C
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRenewalAttemptKernel_continue
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualRenewalAttemptKernel_terminal
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAttemptMark
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAttemptMark_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAttemptMarkedLocation
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAttemptMarkedLocation_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMarkTranslate
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMarkTranslate_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_attempt_mark_closure
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cantor_attempt_mark_tv
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRenewalLeft
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRenewalRight
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRenewalLeft_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRenewalRight_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRecordState
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRecordState_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRenewalValid
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRenewalValid_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedAttemptLeft
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedAttemptRight
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedAttempt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedAttemptLeft_fst
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedAttemptRight_fst
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRecordOpen
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRecordOpen_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedRetryEvent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedTerminalEvent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedRetry
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedTerminal
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedRetry_at_valid
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedRetry_at_invalid
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedTerminal_at_valid
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedTerminal_at_invalid
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_matched_attempt_mass_loss
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRecordLeft
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRecordRight
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRecordLeft_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.matchedRecordRight_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualUnlabelState
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualUnlabelState_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAttemptLeft_project
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAttemptRight_project
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_map_restrict_domination
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_matched_full_left
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_matched_full_right
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_matched_retry_left
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_matched_retry_right
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMarkedTerminalKernel
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_matched_terminal_left
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_matched_terminal_right
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAttemptValidMark
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAttemptValidMark_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAttemptLeft_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualAttemptRight_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedAttempt_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedRetry_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedRetry_iterate_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatchedRetry_decay
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualMatched_attempt_total_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pointOutput_dirac
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_open_pointOutput_series
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_open_markedOutput_series
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pointOutput_mass_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_matched_physical_output_tv
