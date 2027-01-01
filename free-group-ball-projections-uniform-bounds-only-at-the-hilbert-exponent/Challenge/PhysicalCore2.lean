module
public import Challenge.Base
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter UniformSpace Completion CStarMatrix
open scoped ENNReal CStarAlgebra ComplexOrder Topology
attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.isBoundedSMul Lp.simpleFunc.normedSpace
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
set_option maxHeartbeats 1000000
attribute [local instance] originalScopeFactTwo
attribute [local instance] originalScopeFactTwoENNReal
attribute [local instance] originalScopeFactTwoENNRealLiteral

-- Shared actual p=2 core.
abbrev Complete2 (τ:ComplexTracialState A):=Completion (Core2 τ)

-- Shared actual norm-square identity.

end R587
