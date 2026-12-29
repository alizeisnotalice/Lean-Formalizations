module
public import R532.ActualFractionalLowLimit

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFullOscillation_high_tail {α δ s ε C N lam a b:ℝ}
    (hα:0<α)(hα1:α<1)(hδ:δ=1∨δ= -1)(hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)
    (hN:1≤N)(hlam:0<lam)(ha:5/4≤a)(hab:a≤b)(γ κ τ:ℝ)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    ‖∫y in a..b,actualFullOscillation α δ s γ κ τ N lam y‖≤
      (4*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))/(lam*actualFullFracHigh α))*a^(-s+ε):=by
  let v:=actualBesselWeight s γ κ τ N
  let f:=fun y=>lam*actualFullFracPhase α δ y
  let u:=fun y=>lam*actualFullFracSlope α δ y
  let du:=fun y=>lam*actualFullFracCurvature α y
  let c:=actualFullFracHigh α
  have hc:0<c:=actualFullFracHigh_pos hα hα1
  have ha1:1≤a:=(by norm_num : (1:ℝ)≤5/4).trans ha
  have ha0:0<a:=zero_lt_one.trans_le ha1
  have hV:ContDiff ℝ 1 v:=(actualBesselWeight_smooth s γ κ τ N).of_le (by simp)
  have hF:ContinuousOn f (Icc a b):=(continuous_const.mul (actualFullFracPhase_continuous hα δ)).continuousOn
  have hU:ContinuousOn u (Icc a b):=continuousOn_const.mul (actualFullFracSlope_continuousOn α δ ha0)
  have hDU:ContinuousOn du (Icc a b):=continuousOn_const.mul (actualFullFracCurvature_continuousOn α ha0)
  have hL:∀y∈Icc a b,lam*c≤|u y|:=by
    intro y hy
    unfold u
    rw [abs_mul,abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (actualFullFracSlope_high hα hα1 (ha.trans hy.1) hδ) hlam.le
  have hS:∀y∈Icc a b,du y≤0:=fun y hy=>mul_nonpos_of_nonneg_of_nonpos hlam.le
    (actualFullFracCurvature_nonpos hα hα1 (ha0.trans_le hy.1))
  have H:=actualOscillation_first_weighted hab (mul_pos hlam hc) f u du hF hU hDU
    (fun y hy=>(actualFullFracPhase_hasDeriv α δ (ha0.trans_le hy.1)).const_mul lam)
    (fun y hy=>(actualFullFracSlope_hasDeriv α δ (ha0.trans_le hy.1)).const_mul lam)
    hL (Or.inr hS) (fun y=>(v y:ℂ)) (fun y=>((deriv v y:ℝ):ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hV.continuous.continuousOn)
    (Complex.continuous_ofReal.comp_continuousOn hV.continuous_deriv_one.continuousOn)
    (fun y _=>(hV.differentiable (by norm_num) y).hasDerivAt.ofReal_comp)
  simp only [Complex.norm_real,Real.norm_eq_abs] at H
  rw [abs_of_pos (show 0<v b from actualBesselWeight_pos s γ κ τ N b)] at H
  have hEnd:v b≤C*a^(-s+ε):=(hBound b (ha1.trans hab)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha0 hab (by linarith)) hC.le)
  have hI:=actualBesselWeight_integral_deriv_tail hs hε hεs hC γ κ τ hN ha1 hab hBound
  change (∫y in a..b,|deriv v y|)≤_ at hI
  change ‖∫y in a..b,(v y:ℂ)*actualPhaseExp f y‖≤_
  refine H.trans ?_
  calc
    _ ≤ (4/(lam*c))*(C*a^(-s+ε)+C*(|s|+|γ|+|κ|+|τ|)/(s-ε)*a^(-s+ε)):=
      mul_le_mul_of_nonneg_left (add_le_add hEnd hI) (by positivity)
    _ = _:=by change _=(4*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))/(lam*c))*a^(-s+ε);ring

theorem actualImproperPositiveRay_threshold (g:ℝ→ℂ)(hg:Continuous g){D a T:ℝ}(hD:0≤D)(ha:0<a)
    (hTail:∀R≥T,∀S≥R,‖∫y in R..S,g y‖≤D*R^(-a)):
    Tendsto (fun R:ℝ=>∫y in 0..R,g y) atTop (𝓝 (actualImproperPositiveRay g)):=by
  have hC:CauchySeq (fun R:ℝ=>∫y in 0..R,g y):=by
    rw [Metric.cauchySeq_iff']
    intro e he
    have H:Tendsto (fun R:ℝ=>D*R^(-a)) atTop (𝓝 0):=by simpa using (tendsto_rpow_neg_atTop ha).const_mul D
    obtain ⟨A,hA⟩:=eventually_atTop.1 (H.eventually (Iio_mem_nhds he))
    let R:=max T A
    have hR:T≤R:=le_max_left _ _
    refine ⟨R,fun S hS=>?_⟩
    rw [dist_eq_norm,←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 R)
      (hg.intervalIntegrable R S),add_sub_cancel_left]
    exact (hTail R hR S hS).trans_lt (hA R (le_max_right _ _))
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hC)

theorem actualImproperPositiveRay_threshold_error (g:ℝ→ℂ)(hg:Continuous g){D a T:ℝ}(hD:0≤D)(ha:0<a)
    (hTail:∀R≥T,∀S≥R,‖∫y in R..S,g y‖≤D*R^(-a))
    {R:ℝ}(hR:T≤R):
    ‖actualImproperPositiveRay g-(∫y in 0..R,g y)‖≤D*R^(-a):=by
  have H: Tendsto (fun S:ℝ=>(∫y in 0..S,g y)-(∫y in 0..R,g y)) atTop
      (𝓝 (actualImproperPositiveRay g-(∫y in 0..R,g y))):=
    (actualImproperPositiveRay_threshold g hg hD ha hTail).sub_const _
  apply le_of_tendsto H.norm
  filter_upwards [eventually_ge_atTop R] with S hS
  change ‖(∫y in 0..S,g y)-(∫y in 0..R,g y)‖≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 R)
    (hg.intervalIntegrable R S),add_sub_cancel_left]
  exact hTail R hR S hS

def actualFullOscillationRay (α δ s γ κ τ N lam:ℝ):ℂ:=
  actualImproperPositiveRay (actualFullOscillation α δ s γ κ τ N lam)

theorem actualFullOscillationRay_exists {α δ s ε C N lam:ℝ}
    (hα:0<α)(hα1:α<1)(hδ:δ=1∨δ= -1)(hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)
    (hN:1≤N)(hlam:0<lam)(γ κ τ:ℝ)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    Tendsto (fun R:ℝ=>∫y in 0..R,actualFullOscillation α δ s γ κ τ N lam y)
      atTop (𝓝 (actualFullOscillationRay α δ s γ κ τ N lam)):=by
  apply actualImproperPositiveRay_threshold (T:=5/4) (a:=s-ε)
    (D:=4*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))/(lam*actualFullFracHigh α))
    _ (actualFullOscillation_continuous hα δ s γ κ τ N lam)
    (by have hc:=actualFullFracHigh_pos hα hα1;positivity) (by linarith)
  intro R hR S hS
  simpa only [neg_sub,show ε-s= -s+ε by ring] using
    actualFullOscillation_high_tail hα hα1 hδ hs hε hεs hC hN hlam hR hS γ κ τ hBound

theorem actualFullOscillationRay_error {α δ s ε C N lam R:ℝ}
    (hα:0<α)(hα1:α<1)(hδ:δ=1∨δ= -1)(hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)
    (hN:1≤N)(hlam:0<lam)(hR:5/4≤R)(γ κ τ:ℝ)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    ‖actualFullOscillationRay α δ s γ κ τ N lam-(∫y in 0..R,actualFullOscillation α δ s γ κ τ N lam y)‖≤
      (4*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))/(lam*actualFullFracHigh α))*R^(-s+ε):=by
  have H:=actualImproperPositiveRay_threshold_error (T:=5/4) (a:=s-ε)
    (D:=4*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))/(lam*actualFullFracHigh α))
    (actualFullOscillation α δ s γ κ τ N lam) (actualFullOscillation_continuous hα δ s γ κ τ N lam)
    (by have hc:=actualFullFracHigh_pos hα hα1;positivity) (by linarith)
    (fun a ha b hb=>by simpa only [neg_sub,show ε-s= -s+ε by ring] using
      actualFullOscillation_high_tail hα hα1 hδ hs hε hεs hC hN hlam ha hb γ κ τ hBound) hR
  simpa only [neg_sub,show ε-s= -s+ε by ring,actualFullOscillationRay] using H

end
end R532
