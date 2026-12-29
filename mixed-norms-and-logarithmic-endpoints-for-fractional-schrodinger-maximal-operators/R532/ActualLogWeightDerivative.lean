module
public import R532.ActualLogWeightLimit
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualJapanese_hasDeriv (x:ℝ):
    HasDerivAt actualJapanese (x/actualJapanese x) x:=by
  unfold actualJapanese
  have H:HasDerivAt (fun y:ℝ=>1+y^2) (2*x) x:=by
    simpa [mul_comm] using ((hasDerivAt_id x).pow 2).const_add 1
  have HH:=H.sqrt (show (1+x^2:ℝ)≠0 by positivity)
  convert HH using 1
  ring

theorem actualLogStep_hasDeriv {x:ℝ}(hx:0≤x):
    HasDerivAt actualLogStep ((Real.exp 1+x)⁻¹) x:=by
  unfold actualLogStep
  simpa only [id,one_div] using ((hasDerivAt_id x).const_add (Real.exp 1)).log (add_pos_of_pos_of_nonneg (Real.exp_pos _) hx).ne'

theorem actualLogLevel_succ_deriv (j:ℕ)(x:ℝ):
    deriv (actualLogLevel (j+1)) x=(Real.exp 1+actualLogLevel j x)⁻¹*deriv (actualLogLevel j) x:=by
  have hD:=((actualLogLevel_smooth j).differentiable (by norm_num) x).hasDerivAt
  exact ((actualLogStep_hasDeriv (actualLogLevel_pos j x).le).comp x hD).deriv

/-- All original logarithmic levels have logarithmic derivative bounded
by 1/x on the positive half-line, including the base Japanese bracket. -/
theorem actualLogLevel_logderiv_bound (j:ℕ){x:ℝ}(hx:0<x):
    |deriv (actualLogLevel j) x / actualLogLevel j x|≤1/x:=by
  induction j with
  | zero=>
    change |deriv actualJapanese x/actualJapanese x|≤1/x
    rw [(actualJapanese_hasDeriv x).deriv]
    have hj:0<actualJapanese x:=zero_lt_one.trans_le (actualJapanese_ge_one x)
    rw [abs_of_nonneg (div_nonneg (div_nonneg hx.le hj.le) hj.le),div_div]
    apply (div_le_div_iff₀ (mul_pos hj hj) hx).2
    rw [actualJapanese,Real.mul_self_sqrt (by positivity)]
    nlinarith
  | succ j ih=>
    let J:=actualLogLevel j x
    let K:=actualLogStep J
    have hJ:0<J:=actualLogLevel_pos j x
    have hK:1≤K:=actualLogStep_ge_one hJ.le
    have hK0:0<K:=zero_lt_one.trans_le hK
    have hE:0<Real.exp 1+J:=add_pos (Real.exp_pos _) hJ
    have hR:(Real.exp 1+J)⁻¹*J/K≤1:=by
      rw [div_le_one hK0,inv_mul_le_iff₀ hE]
      calc
        J ≤ Real.exp 1+J := by linarith [Real.exp_pos (1:ℝ)]
        _ ≤ (Real.exp 1+J)*K := by nlinarith only [mul_nonneg hE.le (sub_nonneg.mpr hK)]
    rw [actualLogLevel_succ_deriv]
    change |(Real.exp 1+J)⁻¹*deriv (actualLogLevel j) x/K|≤1/x
    have hEq:(Real.exp 1+J)⁻¹*deriv (actualLogLevel j) x/K=
      ((Real.exp 1+J)⁻¹*J/K)*(deriv (actualLogLevel j) x/J):=by field_simp
    rw [hEq,abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg (inv_nonneg.mpr hE.le) hJ.le) hK0.le)]
    exact (mul_le_mul_of_nonneg_right hR (abs_nonneg _)).trans (by simpa only [one_mul,J] using ih)

theorem actualLogLevel_log_hasDeriv (j:ℕ)(x:ℝ):
    HasDerivAt (fun y=>Real.log (actualLogLevel j y)) (deriv (actualLogLevel j) x/actualLogLevel j x) x:=by
  exact ((actualLogLevel_smooth j).differentiable (by norm_num) x).hasDerivAt.log (actualLogLevel_pos j x).ne'

theorem actualLogLevel_scaled_log_hasDeriv (j:ℕ)(N x:ℝ):
    HasDerivAt (fun y=>Real.log (actualLogLevel j (N*(1+y))))
      (N*(deriv (actualLogLevel j) (N*(1+x))/actualLogLevel j (N*(1+x)))) x:=by
  have H:HasDerivAt (fun y:ℝ=>N*(1+y)) N x:=by
    simpa using ((hasDerivAt_id x).const_add 1).const_mul N
  have HH:=(actualLogLevel_log_hasDeriv j (N*(1+x))).comp x H
  simpa only [Function.comp_def,mul_comm] using HH

theorem actualLogLevel_scaled_log_deriv_bound (j:ℕ){N x:ℝ}(hN:0<N)(hx:x∈Icc (-1/4) (1/4)):
    |N*(deriv (actualLogLevel j) (N*(1+x))/actualLogLevel j (N*(1+x)))|≤2:=by
  have hy:0<1+x:=by linarith [hx.1]
  have hY:0<N*(1+x):=mul_pos hN hy
  rw [abs_mul,abs_of_pos hN]
  calc
    _ ≤ N*(1/(N*(1+x))) := mul_le_mul_of_nonneg_left (actualLogLevel_logderiv_bound j hY) hN.le
    _ = 1/(1+x) := by field_simp
    _ ≤ 2 := (div_le_iff₀ hy).2 (by linarith [hx.1])

end
end R532
