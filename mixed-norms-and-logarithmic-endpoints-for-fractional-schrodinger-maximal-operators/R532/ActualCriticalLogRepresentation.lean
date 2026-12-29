module
public import R532.ActualCriticalLogDerivative
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 3000000

def actualCriticalLogPrimitive (γ x y:ℝ):ℝ:=
  (y-x)*deriv (actualCriticalLogSymbol γ) y-actualCriticalLogSymbol γ y

theorem actualCriticalLogPrimitive_hasDeriv (γ x y:ℝ):
    HasDerivAt (actualCriticalLogPrimitive γ x)
      ((y-x)*deriv (deriv (actualCriticalLogSymbol γ)) y) y:=by
  have hM:HasDerivAt (actualCriticalLogSymbol γ) (deriv (actualCriticalLogSymbol γ) y) y:=
    ((actualCriticalLogSymbol_smooth γ).differentiable (by norm_num) y).hasDerivAt
  have hD:ContDiff ℝ ∞ (deriv (actualCriticalLogSymbol γ)):=by simpa only [Function.iterate_one] using ContDiff.iterate_deriv 1 (actualCriticalLogSymbol_smooth γ)
  have hD':HasDerivAt (deriv (actualCriticalLogSymbol γ)) (deriv (deriv (actualCriticalLogSymbol γ)) y) y:=
    (hD.differentiable (by norm_num) y).hasDerivAt
  have H:=(((hasDerivAt_id y).sub_const x).mul hD').sub hM
  unfold actualCriticalLogPrimitive
  change HasDerivAt ((fun z=>id z-x)*deriv (actualCriticalLogSymbol γ)-actualCriticalLogSymbol γ) _ y
  convert H using 1
  simp <;> ring

theorem actualCriticalLogPrimitive_tendsto {γ:ℝ}(hγ:0<γ)(x:ℝ):
    Tendsto (actualCriticalLogPrimitive γ x) atTop (𝓝 0):=by
  have H:=actualCriticalLogSymbol_deriv_scaled_tendsto hγ
  have hM:=actualCriticalLogSymbol_tendsto hγ
  have hInv:Tendsto (fun y:ℝ=>x/y) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul x
  have hL:Tendsto (fun y:ℝ=>(1-x/y)*(y*deriv (actualCriticalLogSymbol γ) y)-actualCriticalLogSymbol γ y) atTop (𝓝 0):=by
    simpa using ((tendsto_const_nhds.sub hInv).mul H).sub hM
  refine hL.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  unfold actualCriticalLogPrimitive
  field_simp [hy.ne'] <;> ring

theorem actualCriticalLog_weight_integrable {γ:ℝ}(hγ:0<γ):
    IntegrableOn (fun a=>a*deriv (deriv (actualCriticalLogSymbol γ)) a) (Ioi (0:ℝ)):=by
  let f:=fun a:ℝ=>a*deriv (deriv (actualCriticalLogSymbol γ)) a
  have hD:ContDiff ℝ ∞ (deriv (actualCriticalLogSymbol γ)):=by simpa only [Function.iterate_one] using ContDiff.iterate_deriv 1 (actualCriticalLogSymbol_smooth γ)
  have hD':ContDiff ℝ ∞ (deriv (deriv (actualCriticalLogSymbol γ))):=by simpa only [Function.iterate_one] using ContDiff.iterate_deriv 1 hD
  have hF:Continuous f:=continuous_id.mul hD'.continuous
  have hTail:IntegrableOn f (Ioi (2:ℝ)):=by
    apply integrableOn_Ioi_deriv_of_nonneg
      (g:=actualCriticalLogPrimitive γ 0) (l:=0) ?_ ?_ ?_ (actualCriticalLogPrimitive_tendsto hγ 0)
    · exact (actualCriticalLogPrimitive_hasDeriv γ 0 2).continuousAt.continuousWithinAt
    · intro x hx
      simpa [f] using actualCriticalLogPrimitive_hasDeriv γ 0 x
    · intro x hx
      exact mul_nonneg (by linarith [hx.out]) (actualCriticalLogSymbol_convex_tail hγ.le hx.out.le)
  have hLocal:IntegrableOn f (Ioc (0:ℝ) 2):=
    (hF.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have he:Ioi (0:ℝ)=Ioc 0 2∪Ioi 2:=by ext x;simp <;> linarith
  rw [he]
  exact hLocal.union hTail

theorem actualCriticalLog_integral_representation {γ:ℝ}(hγ:0<γ){x:ℝ}(hx:0≤x):
    IntegrableOn (fun a=>(a-x)*deriv (deriv (actualCriticalLogSymbol γ)) a) (Ioi x) ∧
    (∫a in Ioi x,(a-x)*deriv (deriv (actualCriticalLogSymbol γ)) a)=actualCriticalLogSymbol γ x:=by
  let F:=fun a:ℝ=>(a-x)*deriv (deriv (actualCriticalLogSymbol γ)) a
  let G:=actualCriticalLogPrimitive γ x
  have hD:ContDiff ℝ ∞ (deriv (actualCriticalLogSymbol γ)):=by simpa only [Function.iterate_one] using ContDiff.iterate_deriv 1 (actualCriticalLogSymbol_smooth γ)
  have hD':ContDiff ℝ ∞ (deriv (deriv (actualCriticalLogSymbol γ))):=by simpa only [Function.iterate_one] using ContDiff.iterate_deriv 1 hD
  have hF:Continuous F:=(continuous_id.sub continuous_const).mul hD'.continuous
  have hI:IntegrableOn F (Ioi x):=by
    apply (show Integrable (fun a=>a*deriv (deriv (actualCriticalLogSymbol γ)) a) (volume.restrict (Ioi x)) from (actualCriticalLog_weight_integrable hγ).mono_set (show Ioi x⊆Ioi 0 from fun a ha=>hx.trans_lt ha)).mono
      hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    dsimp [F]
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha.le),abs_of_nonneg (hx.trans_lt ha).le]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hx) (abs_nonneg _)
  refine ⟨hI,?_⟩
  have hT:=intervalIntegral_tendsto_integral_Ioi x hI tendsto_id
  have hL:Tendsto (fun R:ℝ=>∫a in x..R,F a) atTop (𝓝 (actualCriticalLogSymbol γ x)):=by
    have H:∀R:ℝ,(∫a in x..R,F a)=G R-G x:=by
      intro R
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _=>actualCriticalLogPrimitive_hasDeriv γ x a) (hF.intervalIntegrable _ _)
    simp_rw [H]
    have HT: Tendsto (fun R:ℝ=>G R-G x) atTop (𝓝 (0-G x)):=(actualCriticalLogPrimitive_tendsto hγ x).sub_const _
    simpa [G,actualCriticalLogPrimitive] using HT
  exact tendsto_nhds_unique hT hL

def actualCriticalLogTent (a x:ℝ):ℝ:=max 0 (1-|x|/a)

theorem actualCriticalLogTent_nonneg (a x:ℝ):0≤actualCriticalLogTent a x:=le_max_left _ _

theorem actualCriticalLogTent_le_one {a:ℝ}(ha:0<a)(x:ℝ):actualCriticalLogTent a x≤1:=by unfold actualCriticalLogTent;exact max_le (by norm_num) (sub_le_self _ (div_nonneg (abs_nonneg _) ha.le))

theorem actualCriticalLog_tent_representation {γ:ℝ}(hγ:0<γ)(x:ℝ):
    (∫a in Ioi (0:ℝ),a*deriv (deriv (actualCriticalLogSymbol γ)) a*actualCriticalLogTent a x)=actualCriticalLogSymbol γ x:=by
  obtain ⟨hI,H⟩:=actualCriticalLog_integral_representation hγ (abs_nonneg x)
  have he:∀ᵐa∂volume.restrict (Ioi (0:ℝ)),
      a*deriv (deriv (actualCriticalLogSymbol γ)) a*actualCriticalLogTent a x=
      (Ioi |x|).indicator (fun a=>(a-|x|)*deriv (deriv (actualCriticalLogSymbol γ)) a) a:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    by_cases H:|x|<a
    · rw [indicator_of_mem H,actualCriticalLogTent,max_eq_right (sub_nonneg.mpr ((div_le_one ha).mpr H.le))]
      field_simp [ha.ne'] <;> ring
    · rw [indicator_of_notMem H,actualCriticalLogTent,max_eq_left (sub_nonpos.mpr ((one_le_div ha).mpr (le_of_not_gt H))),mul_zero]
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (show Ioi |x|⊆Ioi 0 from fun a ha=>(abs_nonneg x).trans_lt ha),H]
  by_cases hx:0≤x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),actualCriticalLogSymbol_even]

end
end R532
