module
public import R532.ActualCrossingFamily

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def actualCrossingPhysicalOperatorFamily (α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)
    (χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
    (j:ℕ):ActualL2Operator:=
  (actualCrossingPhysicalData (N:=(2:ℝ)^j) (by positivity) α T hT χ hχ hs E hE hEV B hB hχB).physicalOperator

theorem actualCrossing_dyadic_scaling (j:ℕ)(s:ℝ):
    (2:ℝ)^(-(j:ℝ)*s)=((2:ℝ)^j)^(-s):=by
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
  congr 1
  ring

end
end R532
