module
public import R532.ActualAnnularInterpolationOperator

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

def sharpLpConstant (p:ℝ):ℝ≥0∞:=
  ENNReal.ofReal p*(4:ℝ≥0∞)*ENNReal.ofReal (1/(p-2))+
  ENNReal.ofReal p*(16*(64*annularKernelL1^(4:ℝ)))*ENNReal.ofReal (1/(4-p))

theorem sharpLpConstant_ne_top {p:ℝ}:sharpLpConstant p≠⊤:=by
  unfold sharpLpConstant
  finiteness [annularKernelL1_ne_top]

theorem lineSharpOperator_Lp {a r p:ℝ}(hr:0<r)(hp:2<p)(hp4:p<4)(f:LineL2):
    (∫⁻x,‖lineSharpOperator a r f x‖ₑ^p)≤sharpLpConstant p*(∫⁻x,‖f x‖ₑ^p):=by
  have H:=linear_interpolation volume (lineSharpOperator a r) (lineSharpOperator_measurable a r)
    (lineSharpOperator_add a r) (q:=2) (p:=p) (r:=4) (by norm_num) hp hp4 1 (64*annularKernelL1^(4:ℝ))
    (fun f=>by simpa using lineSharpOperator_two_power a r f)
    (lineSharpOperator_four_power hr) f
  simpa[sharpLpConstant,show (2:ℝ≥0∞)^2=4 by norm_num,show (2:ℝ≥0∞)^4=16 by norm_num] using H

end
end R532.CFJLZSelection
