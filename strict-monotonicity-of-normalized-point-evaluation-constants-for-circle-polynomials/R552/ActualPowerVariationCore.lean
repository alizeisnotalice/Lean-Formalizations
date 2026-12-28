module
public import R552.ActualCirclePolynomial
public import Mathlib.Analysis.InnerProductSpace.NormPow
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace

def powerVariation (p : ℝ) (x v : ℂ) : ℝ :=
  (p*‖x‖^(p-2))*inner ℝ x v

end R552
