module
public import R587.ActualToeplitzFullCompletion
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter UniformSpace Completion CStarMatrix
open scoped CStarAlgebra ComplexOrder ENNReal
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
theorem paperLemma5_1_full (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]:
    ∃ L:Completion (Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability)→L[ℂ]
      Completion (TracialDataCore (matrixTracialState τ hk) p),
      (∀ f,‖L f‖≤‖f‖) ∧
      (∀ f:TracialSimpleData τ p,
        L (show Completion (Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability) from
          (f:Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability))=
        (show Completion (TracialDataCore (matrixTracialState τ hk) p) from
          (show TracialDataCore (matrixTracialState τ hk) p from measurableToeplitz (tracialSimpleFunc τ p f)))):=by
  refine ⟨fullToeplitzMap τ hk p, fullToeplitzMap_contract τ hk p, ?_⟩
  intro f
  rw [fullToeplitzMap_onData]
  exact completedToeplitzMap_simple_agreement τ hk p f

end R587
