module
public import R587.ActualToeplitzSimpleExtension
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter UniformSpace Completion CStarMatrix
open scoped CStarAlgebra ComplexOrder ENNReal
attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.isBoundedSMul Lp.simpleFunc.normedSpace
set_option maxHeartbeats 1000000
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

theorem completedToeplitzMap_simple_agreement (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]
    (f:TracialSimpleData τ p):
    completedToeplitzMap τ hk p (f:Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability)=
      (show Completion (TracialDataCore (matrixTracialState τ hk) p) from
        (show TracialDataCore (matrixTracialState τ hk) p from measurableToeplitz (tracialSimpleFunc τ p f))):=by
  unfold completedToeplitzMap
  let L:TracialSimpleData τ p→ₗ[ℂ]Completion (TracialDataCore (matrixTracialState τ hk) p):=
    Completion.toComplL.toLinearMap.comp (tracialSimpleToeplitzLM τ hk p)
  let e:TracialSimpleData τ p→ₗ[ℂ]Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability:=
    (Lp.simpleFunc.coeToLp Circle (TracialDataCore τ p) ℂ).toLinearMap
  change L.extendOfNorm e (e f)=_
  rw [LinearMap.extendOfNorm_eq (Lp.simpleFunc.denseRange ENNReal.ofReal_ne_top)]
  · rfl
  · refine ⟨1,?_⟩
    intro g
    change ‖(show Completion (TracialDataCore (matrixTracialState τ hk) p) from (tracialSimpleToeplitzLM τ hk p g))‖≤1*‖g‖
    rw [Completion.norm_coe,one_mul]
    exact tracialSimpleToeplitz_bound τ hk p g

end R587
