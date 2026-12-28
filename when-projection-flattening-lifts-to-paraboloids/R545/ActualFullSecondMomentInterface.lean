module
public import R543.ActualANCDyadicFourier

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section

/-- Exact original full-dimensional second moment, expressed with
closed balls (the boundary sphere is Lebesgue-null). -/
def fullProjectionSecondMoment {d:ℕ}(μ:Measure (EVec d)):Prop:=
  ∀η:ℝ,0<η → ∃C:ℝ,0 ≤ C ∧ ∀R:ℝ,1 ≤ R → localFourierMoment μ 1 R ≤ C*R^η


end
end R545.Actual
