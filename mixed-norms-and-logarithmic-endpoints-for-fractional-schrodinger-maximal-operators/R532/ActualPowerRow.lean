module
public import R532.ActualDeletionLebesgue
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace R532
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000

/-- The locally integrable inverse square-root distance, with arbitrary
    value zero on the null diagonal. -/
def actualPowerRow (x y:ℝ):ℝ:=(Real.sqrt |y-x|)⁻¹

theorem actualPowerRow_nonneg (x y:ℝ):0≤actualPowerRow x y:=inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem actualPowerRow_measurable (x:ℝ):Measurable (actualPowerRow x):=by
  unfold actualPowerRow
  fun_prop

theorem actualPowerRow_tailSet (x:ℝ){t:ℝ}(ht:0<t):
    {y| t<actualPowerRow x y}⊆closedBall x ((t⁻¹)^2):=by
  intro y hy
  change t<(Real.sqrt |y-x|)⁻¹ at hy
  have hS:0<Real.sqrt |y-x|:=lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h=>by rw[←h,inv_zero] at hy;linarith)
  have hMul:= (lt_div_iff₀ hS).1 (show t<1/Real.sqrt |y-x| by simpa only [one_div] using hy)
  have hInv:Real.sqrt |y-x|≤t⁻¹:=by
    rw[←one_div]
    exact (le_div_iff₀ ht).2 (by rw[mul_comm];exact hMul.le)
  rw[mem_closedBall,Real.dist_eq]
  have hSq:=Real.sq_sqrt (abs_nonneg (y-x))
  exact hSq ▸ pow_le_pow_left₀ hS.le hInv 2

theorem actualPowerRow_tail (x:ℝ){t:ℝ}(ht:0<t):
    volume {y|t<actualPowerRow x y}≤ENNReal.ofReal (2*t^(-2:ℝ)):=by
  refine (measure_mono (actualPowerRow_tailSet x ht)).trans_eq ?_
  rw[Real.volume_closedBall,Real.rpow_neg ht.le,Real.rpow_two,inv_pow]

end
end R532
