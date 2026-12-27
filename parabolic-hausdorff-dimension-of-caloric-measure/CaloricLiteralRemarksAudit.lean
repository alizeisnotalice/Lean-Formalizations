module

public import Caloric.ActualNormalizedContactShift
public import Caloric.ActualHalfspaceDimension

@[expose] public section


/-! Direct verification of the exact supplemental original
contact-map uniqueness remark and actual halfspace benchmark.
Source-only until author kernel elaboration. -/
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contactShiftJet_det
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.alteredContact_actual_zeroH_matrix
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_alteredContact_zeroH_det
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalized_time_shift_constraints
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactShiftChart_hasFDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalized_contact_time_shift_unique
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.zeroHJetGraph_smooth
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.zeroHJetGraph_spatialGradient
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.zeroHJetGraph_Hessian
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.zeroHJetGraph_mixed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.zeroHJetGraph_time
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.normalized_contact_time_shift_actual_unique
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_elapsed_marginal
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_density_test
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_density
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspaceHeight_exitTime
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspaceReportAt_exitPoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_density_at_pole_test
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_density_strict_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_density_formula
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_time_ball
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_caloric_gauge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.halfspaceBoundary_dim_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_para_zero_dim_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_caloric_mass_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_dimension
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_halfspace_dimension_at_pole
