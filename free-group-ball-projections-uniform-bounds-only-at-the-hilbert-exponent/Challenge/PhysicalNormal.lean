module
public import Challenge.PhysicalTime2
@[expose] public section
noncomputable section
namespace R587
open Set Filter UniformSpace Completion
open scoped Topology CStarAlgebra ComplexOrder ComplexInnerProductSpace
universe u
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
attribute [local instance] originalScopeFactTwo
instance tracialDataCore2Inner {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
    (τ:ComplexTracialState A):InnerProductSpace ℂ (Core2 τ):=
  originalScopeCore2InnerFrom τ (actualTracialDataCore τ 2 originalScopeFactTwo.out)

def tracialBoundedBall {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
    (τ:ComplexTracialState A)(C:ℝ):Set (Complete2 τ):=
  {v|∃a:A,‖a‖≤C ∧ ((show Core2 τ from a):Complete2 τ)=v}

end R587
