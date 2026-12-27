module

public import Caloric.ActualEntropyTaylor
public import Caloric.ActualEntropyRanges
public import Caloric.ActualPairMediumEntropy
public import Caloric.ActualPairMediumIntegral

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropyTaylorEnvelope_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exp_half_ge_self
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exp_neg_sq_le_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropyTaylor_small
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropyTaylor_large
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropyTaylor_second_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropyPower_hasDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropyPower_first_hasDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_entropy_Taylor_of_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_entropy_Taylor
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropyTaylor_late
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarEntropy_nonpos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarEntropy_monotone_above_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarEntropy_early
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.scalarEntropy_derivative_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_entropy_medium_lipschitz
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_entropy_far_nonpositive
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.earlyEntropyEnvelope_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_early_entropy_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_early_entropy_numeric
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualClosedPairEntropy_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actualClosedPairError_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOutputError_toReal_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairOutputError_ne_top
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_closed
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_pair_output_medium_caps
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_comparison_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.real_medium_range
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_comparison_entropy_eq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_entropy_pointwise
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairWidth_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairWidth_sq_lt_25
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_jitter_joint_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairDrift_measurable_global
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairProxy_measurable_global
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairMediumJitter_measurable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairMediumJitter_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairMediumDrift_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairMediumProxy_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairJitterCoeff_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_jitter_lintegral_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_error_lintegral_bound
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_integrable_jitter
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_integrable_error
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_integral_jitter
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_integral_error
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_productAEBounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_entropy_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_medium_entropy_integral_bound
