module
public import R545.ActualCriticalExponent
public import R545.ActualPositiveDensityL2
public import R545.ActualFejerLowerMoment

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section

/-- A precise intermediate finite-time analytic estimate. The exponent
is the manuscript's fixed q. This is a proof interface, not an axiom;
a final main theorem must discharge it with a genuine critical estimate. -/
def ActualCriticalDensityBound (d:ℕ):Prop:=
  ∀η:ℝ,0<η→∃C:ℝ,0≤C ∧ ∀R L:ℝ,1≤R→1≤L→
    ∀f:EVec d→ℝ,Measurable f→(∀x,0≤f x)→Integrable f→
      Integrable (fun x=>f x^2)→(∫x,f x)≤1→
      (∀ᵐx∂volume,x∉closedBall 0 (2*L)→f x=0)→
      actualOpenRealMoment ((actualPositiveDensity f).map (paraboloidMap (d:=d))) (paraboloidCriticalExponent d) R≤
        C*(R*L)^η*(1+(∫x,f x^2)^(paraboloidCriticalExponent d/2))

end
end R545.Actual
