module
public import Challenge.PhysicalLocalized
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion
open scoped ENNReal Topology CStarAlgebra ComplexOrder
universe u
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
attribute [local instance] originalScopeFactTwo
attribute [local instance] originalScopeFactTwoENNReal

def SamePhysicalTracialField (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)][Fact (1≤q)]
    (f:ActualTimeP τ p)(g:ActualTimeP τ q):Prop:=
  ∃J:CompleteP τ q→L[ℂ]CompleteP τ p,
    (∀a:A,J ((show TracialDataCore τ q from a):CompleteP τ q)=
      ((show TracialDataCore τ p from a):CompleteP τ p)) ∧
    (∀ᵐz∂circleProbability,f z=J (g z))

end R587
