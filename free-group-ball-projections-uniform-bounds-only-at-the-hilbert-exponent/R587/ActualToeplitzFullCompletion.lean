module
public import R587.ActualToeplitzCompleteAgreement
public import Mathlib.Topology.Algebra.LinearMapCompletion
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter UniformSpace Completion CStarMatrix
open scoped CStarAlgebra ComplexOrder ENNReal
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

def fullToeplitzMap (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]:
    Completion (Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability)→L[ℂ]
      Completion (TracialDataCore (matrixTracialState τ hk) p):=
  (completedToeplitzMap τ hk p).fromCompletion

theorem fullToeplitzMap_onData (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]
    (f:Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability):
    fullToeplitzMap τ hk p f=completedToeplitzMap τ hk p f:=by
  unfold fullToeplitzMap
  rw [ContinuousLinearMap.fromCompletion_apply_coe]

/-- Exact completed tracial Lp contractivity for arbitrary input, including
the closure of all measurable simple operator-valued data. -/
theorem fullToeplitzMap_contract (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]
    (f:Completion (Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability)):
    ‖fullToeplitzMap τ hk p f‖≤‖f‖:=by
  induction f using Completion.induction_on with
  | hp=>exact isClosed_le (by fun_prop) (by fun_prop)
  | ih f=>rw [fullToeplitzMap_onData,Completion.norm_coe];exact completedToeplitzMap_contract τ hk p f

end R587
