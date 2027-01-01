module
public import Challenge.PhysicalCore2
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter UniformSpace Completion
open scoped ENNReal CStarAlgebra ComplexOrder Topology
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
attribute [local instance] originalScopeFactTwo
attribute [local instance] originalScopeFactTwoENNReal
attribute [local instance] originalScopeFactTwoENNRealLiteral
abbrev ActualTime2 (τ:ComplexTracialState A):=Lp (Complete2 τ) (ENNReal.ofReal 2) circleProbability

end R587
