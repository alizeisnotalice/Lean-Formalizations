module

public import Caloric.ActualStaticPairExit
public import Caloric.ActualStaticPairMeasure
public import Caloric.ActualKernelJensen
public import Caloric.ActualReleaseAttempt
public import Caloric.ActualReleaseMass
public import Caloric.ActualReleaseJointDensity
public import Caloric.ActualReleaseFlux
public import Caloric.ActualReleaseError
public import Caloric.ActualPositiveErrorTools

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairDomain_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairTime_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairEnd_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairTime_finite
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairEnd_at_point
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairTime_inside
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorLeftDomain_open
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorLeftTime_eq_ray
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairTime_left_exterior
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairTime_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairEnd_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_map_restrict_ae_congr
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairLaw_inside_right
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairLaw_inside_left
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairLaw_left_exterior
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairLaw_left_exterior_other
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairLaw_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairLaw_right_exterior
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairLaw_right_exterior_other
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairLaw_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.joint_rayDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairRightDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairLeftDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairRightDensity_actual
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairLeftDensity_actual
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_weighted_Jensen
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.kernelRow_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.kernelAction_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.kernelWeightedColumn_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_kernel_weighted_energy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_kernel_column_energy
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lineSpaceTime_coord
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lineSpaceTime_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseFrame_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_releaseFrame_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lineJoint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseJointTime_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseJointEnd_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_releaseAttempt_same_path
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_release_law_apply
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.gaussian_ae_static_pair
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseRightDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseLeftDensity_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_release_right_density
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_release_left_density
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_staticPair_mass_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_release_mass_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_release_density_mass_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releasePDF_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releasePDF_gaussian
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseRightDensityLeb_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseLeftDensityLeb_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseRightDensityLeb_exact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseLeftDensityLeb_exact
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_releaseRightDensityLeb_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_releaseLeftDensityLeb_law
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseGaussian_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseGaussian_displace_mono
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rayDensity_nonneg_at
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorRelease_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorReleaseFlux_adjacent
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorReleaseFlux_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pocketReleaseRightFlux_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pocketReleaseLeftFlux_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseRightFlux_split
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.lineSpaceTime_neg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releasePDF_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pocketLeftSafe_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.staticPairDensity_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseLeftDensityLeb_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pocketReleaseLeftFlux_reflect
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseLeftFlux_split
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_release_total_density_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorReleaseFlux_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorReleaseFlux_zero_nonpos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorReleaseFlux_displaced_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.rayDensity_lintegral_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorReleaseFlux_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorReleaseFlux_adjacent_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorReleaseFlux_displacement_mass
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.releaseGaussian_uniform_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_displaced_exterior_error
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pocketFlux_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOutputError_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_release_pair_comparison_error
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOutputError_eq_edist
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOutputError_mul_left
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOutputError_add_same
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOutputError_le_of_two
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.le_add_pairOutputError_left
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.le_add_pairOutputError_right
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOutputError_add_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOutputError_tsum_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOutputError_lintegral_le
