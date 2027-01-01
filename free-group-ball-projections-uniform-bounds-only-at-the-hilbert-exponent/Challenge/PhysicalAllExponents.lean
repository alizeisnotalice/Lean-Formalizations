module
public import Challenge.PhysicalNormal
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion
open scoped ENNReal Topology CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

abbrev CompleteP (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]:=Completion (TracialDataCore τ p)

abbrev TimeCoreP (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]:=Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability

abbrev TimeCompleteP (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]:=Completion (TimeCoreP τ p)

abbrev ActualTimeP (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]:=Lp (CompleteP τ p) (ENNReal.ofReal p) circleProbability

end R587
