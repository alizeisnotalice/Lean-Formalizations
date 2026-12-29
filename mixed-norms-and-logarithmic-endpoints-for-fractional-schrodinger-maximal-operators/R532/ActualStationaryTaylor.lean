module
public import R532.ActualFresnelLimit
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualStationary_scale_zero (z:ℝ):
    Tendsto (fun L:ℝ=>z/L) atTop (𝓝 0):=by
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=z)).mul tendsto_inv_atTop_zero

/-- True second-order Taylor limit at a differentiable stationary point,
with the large parameter written as the square of the rescaling. -/
theorem actualStationary_taylor {f:ℝ→ℝ}(hf:ContDiff ℝ 2 f)(h0:deriv f 0=0)(z:ℝ):
    Tendsto (fun L:ℝ=>L^2*(f (z/L)-f 0)) atTop
      (𝓝 (iteratedDeriv 2 f 0/2*z^2)):=by
  have hT:=Real.taylor_tendsto (f:=f) (x₀:=0) (n:=2) convex_univ (mem_univ _) hf.contDiffOn
  have hP(x:ℝ):taylorWithinEval f 2 univ 0 x=f 0+iteratedDeriv 2 f 0/2*x^2:=by
    rw [show (2:ℕ)=1+1 by rfl,taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval]
    simp [iteratedDerivWithin_univ,iteratedDeriv_one,h0,smul_eq_mul]
    ring
  simp only [hP,nhdsWithin_univ,sub_zero] at hT
  by_cases hz:z=0
  · subst z;simp
  have hS:=hT.comp (actualStationary_scale_zero z)
  have hR:Tendsto (fun L:ℝ=>((f (z/L)-(f 0+iteratedDeriv 2 f 0/2*(z/L)^2))/(z/L)^2)*z^2)
      atTop (𝓝 0):=by
    simpa using hS.mul_const (z^2)
  have hC:=hR.add (tendsto_const_nhds (x:=iteratedDeriv 2 f 0/2*z^2))
  rw [zero_add] at hC
  apply hC.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  change (f (z/L)-(f 0+iteratedDeriv 2 f 0/2*(z/L)^2))/(z/L)^2*z^2+
    iteratedDeriv 2 f 0/2*z^2=L^2*(f (z/L)-f 0)
  field_simp [hz,hL.ne']
  ring

end
end R532
