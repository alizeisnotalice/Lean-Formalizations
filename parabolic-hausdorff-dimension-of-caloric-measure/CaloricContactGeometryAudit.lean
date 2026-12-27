module

public import Caloric.ContactJacobian
public import Caloric.ActualAreaReceiver
public import Caloric.ActualContactSelect
public import Caloric.ActualContactDerivatives
public import Caloric.ActualMatrixContact
public import Caloric.ActualSpatialHessian
public import Caloric.ActualContactJacobian
public import Caloric.ActualContactCover
public import Caloric.ActualOpeningThreshold
public import Caloric.ActualContactTaylor
public import Caloric.ActualContactEnergyBudget
public import Caloric.ActualContactAreaLoss
public import Caloric.ActualLossCauchy
public import Caloric.ActualLossScalar
public import Caloric.ActualContactLossBound
public import Caloric.ActualOpeningSpectrum
public import Caloric.ActualLiteralContactCover
public import Caloric.ActualLiteralContactLoss

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.contact_block_jacobian
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.contact_jacobian
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contact_cover_measure_domination
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contact_cover_weighted_lintegral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contact_cover_weighted_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactRadius_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactRadius_sq_gt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exists_firstContact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.firstContact_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.firstContact_gradient
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.firstContact_map_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.globalMax_second_deriv_nonpos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.firstContact_timeDerivative
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.norm_line_sq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.firstContact_directionalSecond_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.nonneg_prod_le_arith_power
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contact_psd_product_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gradientRestriction_inner
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.spatialGradient_eq_restriction
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.timeDerivative_eq_deriv
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.fderiv_smooth_two
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.smooth_spatialGradient
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.fullGradientDerivative_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.spatialHessian_inner
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.spatialHessian_symmetric
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.directionalSecond_eq_hessian
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.firstContact_hessian_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.HessianMatrix_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.HessianMatrix_transpose
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactSpatialBlock_posSemidef
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactMap_hasFDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.fderiv_spaceTime_split
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactTimeDerivative_factor
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.spatialBasis_coord
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactSpatial_left_coord
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactSpatial_right_coord
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactRow_dot
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactMap_actual_matrix
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contactJacobian_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contact_trace_heatDefect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contactJacobian_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.spatialHessian_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.timeDerivative_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactAdmissible_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.firstContact_admissible
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactMap_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactLoss_mem_Icc
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rayleighSet_nonempty
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rayleigh_inner_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rayleighSet_bddAbove
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rayleighMax_le_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rayleighMax_diff_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rayleighMax_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactOpening_ge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactOpening_slope
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactOpening_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactOpening_le_iff
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contact_ordinary_jets
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.compact_fderiv_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.compact_ordinary_taylor
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactMap_taylor_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactB_square_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.compact_plateau_above_time
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_square_heat_chain
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.integral_restrict_of_point_support
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_local_energy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactB_eq_ordinary_sum
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contactB_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactMap_contDiff_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactJacobian_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactLoss_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.compact_restrict_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.compact_restrict_bounded_mul
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactLoss_bounds_on
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_area_inequality
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_area_loss_difference
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactJetEnergy_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactB_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactLoss_weighted_cauchy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.opening_loss_absorb
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_loss_taylor_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_contact_loss_uniform
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualSpatialHessian_isSymmetric
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rayleighMax_topEigenvalue
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.contactOpening_literal_eigenvalue
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_literal_contact_cover
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_literal_contact_loss
