module
public import R545.ActualCriticalEndpointAssembly
public import R545.ActualCriticalDensityProof

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace ComplexConjugate
noncomputable section

/-- The original fixed critical output exponent for all Borel probabilities
with the full projection second moment hypothesis. The density TT* estimate
is a proved theorem, not an extra premise. -/
theorem actual_paraboloid_critical_endpoint {d : ℕ} (hd : 0 < d)
    (μ : Measure (EVec d)) [IsProbabilityMeasure μ]
    (hM : fullProjectionSecondMoment μ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      actualOpenRealMoment (μ.map (paraboloidMap (d := d))) (paraboloidCriticalExponent d) R ≤ C * R ^ ε :=
  actual_full_second_moment_endpoint_of_critical hd (actual_critical_density_bound d hd) μ hM

end
end R545.Actual
