module

public import R193

@[expose] public section

open MeasureTheory Set Real
open R193 R193.Actual
open scoped ENNReal
universe v

-- Independent expected theorem on actual finite-dimensional Banach-polynomial class.
-- The explicit Fradelizi comparison is an unproved input, not a standard axiom.
example (hF : FradeliziExpBridge.{v})
    (n : ℕ) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    (P : (Fin n →₀ ℕ) →₀ E) (k : ℕ) (hk : 1 ≤ k)
    (hP : ∀ m ∈ P.support, (∑ i : Fin n, m i) ≤ k)
    (r u : ℝ) (hr : 0<r) (hu : 0<u)
    (hI : Integrable (fun x => ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r) μ)
    (hN : 0 < (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂μ)^(1/r)) :
    μ.real {x | ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ≤ u} ≤
      (if 2 ≤ k then C_high k r (Real.Gamma (1+(k:ℝ)*r)) else C_affine r (Real.Gamma (1+(k:ℝ)*r))) *
      (u / (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂μ)^(1/r))^(1/(k:ℝ)) := by
  simpa only [C_kr, expMoment, vpSize, vpEval, momentNorm] using
    actual_polynomial_logconcave_upper hF μ hμ P hk hP hr hu hI hN

#check actual_polynomial_logconcave_upper
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_polynomial_body_upper
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_fixed_dimension_isLeast
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_fixed_dimension_least_constant
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_exponential_least_constant
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_simplex_marginal
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_higherDegree_simplex
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_affine_simplex
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_higherDegree_exponential
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_affine_exponential
-- Auxiliary axiom audit in scripts/auxiliary.json

#check exponentialLaw_logConcave_compacts
-- Auxiliary axiom audit in scripts/auxiliary.json
#check exponentialCoordLaw_logConcave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logconcave_least_constant
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logconcave_isLeast
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_Remez_endpoint
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_Remez_interval
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_Remez_vector_line
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_Remez_vector_sublevel_line
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actualDilation_subset
-- Auxiliary axiom audit in scripts/auxiliary.json
#check expBridge_of_closedDilation
-- Auxiliary axiom audit in scripts/auxiliary.json
#check bodyBridge_of_closedDilation
-- Auxiliary axiom audit in scripts/auxiliary.json

example (hD : LogConcaveClosedDilation) : FradeliziExpBridge.{v} :=
  expBridge_of_closedDilation hD

example (hD : BodyClosedDilation) : FradeliziBodyBridge.{v} :=
  bodyBridge_of_closedDilation hD

#check actual_uniform_volume_dilation
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_body_one_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_body_one_simplex_bridge
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_polynomial_body_one_upper
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_body_one_isLeast
-- Auxiliary axiom audit in scripts/auxiliary.json

#check realDilation_prefix_volume
-- Auxiliary axiom audit in scripts/auxiliary.json
#check exponentialLaw_prefix_formula
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_exponential_dilation_closed
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_exponential_coord_bridge
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_exponential_coord_upper
-- Auxiliary axiom audit in scripts/auxiliary.json

#check logConcave_measurable_mix
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_scalar_affine_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check vpEval_real_affine
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_scalar_affine_polynomial_bridge
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logconcave_scalar_affine_upper
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logconcave_scalar_affine_isLeast
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_PL_real
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_PL_pi
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_BM_mul
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_BM_compact
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_BM_compact_mix
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_body_compact_power_mix
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_body_measurable_power_mix
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_body_scalar_affine_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_body_scalar_affine_bridge
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_body_scalar_affine_upper
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_body_scalar_affine_isLeast
-- Auxiliary axiom audit in scripts/auxiliary.json

#check logMassProfile_integral
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logconcave_PL_finite
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logConcave_withDensity
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_affine_weighted_logConcave
-- Auxiliary axiom audit in scripts/auxiliary.json

#check CompactProbability.law_ofProbability
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.mass_closed_superlevel
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.actual_logConcave_states_compact
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.actual_localization_maximizer
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.shiftedState_logConcave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.extremizer_no_affine_covariance
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.extremizer_probe_zero
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.extremizer_supported_line
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.actual_compact_logConcave_line_localization
-- Auxiliary axiom audit in scripts/auxiliary.json

#check vpAffine_two_point_bound
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.actual_compact_Banach_affine_closed_mass
-- Auxiliary axiom audit in scripts/auxiliary.json
#check normalizedRestriction_logConcave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.restrictionState_ambientLaw
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_Banach_affine_compact_events
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_Banach_affine_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_Banach_affine_polynomial_bridge
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logconcave_Banach_affine_upper
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_weighted_prefix_right
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_weighted_suffix_left
-- Auxiliary axiom audit in scripts/auxiliary.json
#check decreasingRearrangement_level
-- Auxiliary axiom audit in scripts/auxiliary.json
#check decreasingRearrangement_total
-- Auxiliary axiom audit in scripts/auxiliary.json
#check decreasingRearrangement_logConcave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check logConcaveDensity_superlevel_bathtub
-- Auxiliary axiom audit in scripts/auxiliary.json

#check decreasingRearrangement_top_mass
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_central_density_budget
-- Auxiliary axiom audit in scripts/auxiliary.json
#check central_interval_right
-- Auxiliary axiom audit in scripts/auxiliary.json
#check central_interval_left
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logConcave_density_dilation_compact
-- Auxiliary axiom audit in scripts/auxiliary.json

#check normalizedTent_lintegral
-- Auxiliary axiom audit in scripts/auxiliary.json
#check smoothedCoordinateDensity_probability
-- Auxiliary axiom audit in scripts/auxiliary.json
#check smoothedCoordinateDensity_logConcave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check smoothedCoordinateDensity_preserves_mass
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.polynomial_line_supported_closed_mass
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.actual_compact_logConcave_polynomial_closed_mass
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logConcave_polynomial_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_FradeliziExpBridge
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logConcave_polynomial_upper_unconditional
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logConcave_polynomial_isLeast
-- Auxiliary axiom audit in scripts/auxiliary.json

#check normalizedVolume_powerConcave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check normalizedRestriction_powerConcave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.actual_powerConcave_states_closed
-- Auxiliary axiom audit in scripts/auxiliary.json
#check affine_projection_no_atom
-- Auxiliary axiom audit in scripts/auxiliary.json
#check affine_cdf_exists_unique_median
-- Auxiliary axiom audit in scripts/auxiliary.json
#check affine_two_mass_bisection
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.cutState_powerConcave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.actual_compact_powerConcave_line_localization
-- Auxiliary axiom audit in scripts/auxiliary.json

-- Final exact independently expanded original theorem, with no geometric premise.
example (n : ℕ) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    (P : (Fin n →₀ ℕ) →₀ E) (k : ℕ) (hk : 1 ≤ k)
    (hP : ∀ m ∈ P.support, (∑ i : Fin n, m i) ≤ k)
    (r u : ℝ) (hr : 0<r) (hu : 0<u)
    (hI : Integrable (fun x => ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r) μ)
    (hN : 0 < (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂μ)^(1/r)) :
    μ.real {x | ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ≤ u} ≤
      (2:ℝ)^(2-1/(k:ℝ))*Real.Gamma (1+(k:ℝ)*r)^(1/((k:ℝ)*r)) *
      (u / (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂μ)^(1/r))^(1/(k:ℝ)) := by
  have H := actual_logConcave_polynomial_upper_unconditional μ hμ P hk hP hr hu hI hN
  rw [actual_logConcave_constant_formula hk hr] at H
  exact H

example (n : ℕ) (hn : 1≤n) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : Set (Fin n → ℝ)) (hK : IsConvexBody K)
    (P : (Fin n →₀ ℕ) →₀ E) (k : ℕ) (hk : 1 ≤ k)
    (hP : ∀ m ∈ P.support, (∑ i : Fin n, m i) ≤ k)
    (r u : ℝ) (hr : 0<r) (hu : 0<u)
    (hI : Integrable (fun x => ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r) (normalizedVolume K))
    (hN : 0 < (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂(normalizedVolume K))^(1/r)) :
    (normalizedVolume K).real {x | ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ≤ u} ≤
      (if 2≤k then
        (2:ℝ)^(2-1/(k:ℝ))*((n:ℝ)^((k:ℝ)*r)*Real.Gamma (1+(k:ℝ)*r)*Real.Gamma (1+(n:ℝ))
          / Real.Gamma (1+(n:ℝ)+(k:ℝ)*r))^(1/((k:ℝ)*r))
       else max 1 (2*((n:ℝ)^((k:ℝ)*r)*Real.Gamma (1+(k:ℝ)*r)*Real.Gamma (1+(n:ℝ))
          / Real.Gamma (1+(n:ℝ)+(k:ℝ)*r))^(1/r))) *
      (u / (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂(normalizedVolume K))^(1/r))^(1/(k:ℝ)) := by
  simpa only [C_kr,C_high,C_affine,simplexMoment,vpSize,vpEval,momentNorm] using
    actual_polynomial_body_upper_unconditional hn hK P hk hP hr hu hI hN

#check needleCDF_power_concave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check needleDensity_power_concave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check needleCutDensity_restricted_measure
-- Auxiliary axiom audit in scripts/auxiliary.json
#check decreasingRearrangement_powerConcave
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_BBL_real
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_central_density_budget_clock
-- Auxiliary axiom audit in scripts/auxiliary.json
#check top_mass_positive_clock
-- Auxiliary axiom audit in scripts/auxiliary.json
#check positiveMassClock_slope
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_power_density_dilation_compact
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_power_cut_dilation
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_power_affine_dilation
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.power_polynomial_line_supported_closed_mass
-- Auxiliary axiom audit in scripts/auxiliary.json
#check CompactProbability.actual_compact_powerConcave_polynomial_closed_mass
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_powerConcave_polynomial_tail
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_FradeliziBodyBridge
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_polynomial_body_upper_unconditional
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_fixed_dimension_isLeast_unconditional
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logConcave_Banach_isLeast
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_body_Banach_isLeast
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_logConcave_constant_formula
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_theorem_1_1
-- Auxiliary axiom audit in scripts/auxiliary.json
