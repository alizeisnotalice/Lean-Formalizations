module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology Interval
noncomputable section
set_option maxHeartbeats 5000000

def criticalTimeKernel (L R q:ℝ)(t:ℝ):ℝ≥0∞:=
  (Icc (-2*R) (2*R)).indicator (fun u=>ENNReal.ofReal ((max ((L^2)⁻¹) |u|)^(-2/q))) t

theorem criticalTimeKernel_measurable (L R q:ℝ):Measurable (criticalTimeKernel L R q):=by
  unfold criticalTimeKernel
  apply Measurable.indicator _ measurableSet_Icc
  exact ((measurable_const.max continuous_abs.measurable).pow_const _).ennreal_ofReal

theorem actual_inv_max_interval {A B:ℝ}(hA:0<A)(hAB:A≤B):
    (∫t in 0..B,(max A |t|)⁻¹)=1+Real.log (B/A):=by
  let f:=fun t:ℝ=>(max A |t|)⁻¹
  have hf:Continuous f:=(continuous_const.max continuous_abs).inv₀ (fun t=>
    ne_of_gt (hA.trans_le (le_max_left _ _)))
  have h1:(∫t in 0..A,f t)=1:=by
    have H:=intervalIntegral.integral_congr (μ:=volume) (f:=f) (g:=fun _=>A⁻¹) (a:=0) (b:=A) (fun t ht=>by
      have h:Icc (0:ℝ) A=[[0,A]]:=(uIcc_of_le hA.le).symm
      rw[←h] at ht
      dsimp[f]
      rw[abs_of_nonneg ht.1,max_eq_left ht.2])
    rw[H,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_inv_cancel₀ hA.ne']
  have h2:(∫t in A..B,f t)=Real.log (B/A):=by
    refine (intervalIntegral.integral_congr (f:=f) (g:=fun t=>t⁻¹) (fun t ht=>?_)).trans
      (integral_inv_of_pos hA (hA.trans_le hAB))
    rw[uIcc_of_le hAB] at ht
    dsimp[f]
    rw[abs_of_nonneg (hA.le.trans ht.1),max_eq_right ht.1]
  change (∫t in 0..B,f t)=_
  rw[←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),h1,h2]

theorem actual_inv_max_symmetric {A B:ℝ}(hA:0<A)(hAB:A≤B):
    (∫t in Icc (-B) B,(max A |t|)⁻¹)=2*(1+Real.log (B/A)):=by
  let f:=fun t:ℝ=>(max A |t|)⁻¹
  have hB:0<B:=hA.trans_le hAB
  have hf:Continuous f:=(continuous_const.max continuous_abs).inv₀ (fun t=>
    ne_of_gt (hA.trans_le (le_max_left _ _)))
  have hsym:(∫t in -B..0,f t)=(∫t in 0..B,f t):=by
    have H:=intervalIntegral.integral_comp_neg (f:=f) (a:=0) (b:=B)
    simp only[neg_zero] at H
    rw[←H]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp[f];rw[abs_neg]
  rw[integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith),
    ←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ 0) (hf.intervalIntegrable 0 _),hsym]
  rw[actual_inv_max_interval hA hAB]
  ring

/-- True time-kernel critical energy, with the literal logarithm including
the exact finite cutoff scale. -/
theorem actual_critical_time_kernel_energy {L R q:ℝ}(hL:1≤L)(hR:1≤R)(hq:2<q):
    (∫⁻t,(criticalTimeKernel L R q t)^(q/2))=
      ENNReal.ofReal (2*(1+Real.log (2*R*L^2))):=by
  have hLp:0<L:=by linarith
  have hRp:0<R:=by linarith
  have hq0:0<q:=by linarith
  let A:ℝ:=(L^2)⁻¹
  have hA:0<A:=by dsimp[A];positivity
  have hAB:A≤2*R:=by
    have hh:A≤1:=inv_le_one₀ (by positivity) |>.2 (by nlinarith)
    linarith
  have he:(fun t:ℝ=>(criticalTimeKernel L R q t)^(q/2))=
      (Icc (-2*R) (2*R)).indicator (fun t=>ENNReal.ofReal ((max A |t|)⁻¹)):=by
    funext t
    by_cases ht:t∈Icc (-2*R) (2*R)
    · unfold criticalTimeKernel
      rw[indicator_of_mem ht,indicator_of_mem ht]
      change (ENNReal.ofReal ((max A |t|)^(-2/q)))^(q/2)=_
      have hM:0≤max A |t|:=hA.le.trans (le_max_left _ _)
      rw[ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM _) (by linarith : 0≤q/2),
        ←Real.rpow_mul hM,show (-2/q)*(q/2)=-1 by field_simp,Real.rpow_neg_one]
    · unfold criticalTimeKernel
      rw[indicator_of_notMem ht,indicator_of_notMem ht,ENNReal.zero_rpow_of_pos (by positivity)]
  rw[he,lintegral_indicator measurableSet_Icc]
  have hF:Continuous (fun t:ℝ=>(max A |t|)⁻¹):=
    (continuous_const.max continuous_abs).inv₀ (fun t=>ne_of_gt (hA.trans_le (le_max_left _ _)))
  have hI:IntegrableOn (fun t:ℝ=>(max A |t|)⁻¹) (Icc (-2*R) (2*R)):=
    hF.continuousOn.integrableOn_compact isCompact_Icc
  rw[←ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun t=>inv_nonneg.mpr (hA.le.trans (le_max_left _ _))),
    show -2*R=-(2*R) by ring,actual_inv_max_symmetric hA hAB]
  dsimp[A]
  rw[div_inv_eq_mul] <;> ring_nf

end
end R545.Actual
