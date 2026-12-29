module
public import R532.ActualKernelEnvelopePhase

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual envelope nonstationary interval estimate, with true positive
frequency amplitude and full normalized slope lower bound. -/
theorem actualEnvelope_nonstationary {α δ T s ε C N a b:ℝ}
    (hα:0<α)(hα1:α<1)(hT:0≤T)(hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)
    (hN:1≤N)(ha:1≤a)(hab:a≤b)(γ κ τ:ℝ)
    (hSlope:∀y∈Icc a b,1/2≤|actualEnvelopeSlope α δ T y|)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    ‖∫y in a..b,actualEnvelopeOscillation α δ s γ κ τ N T y‖≤
      8*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))*a^(-s+ε):=by
  let v:=actualBesselWeight s γ κ τ N
  let f:=actualEnvelopePhase α δ T
  let u:=actualEnvelopeSlope α δ T
  let du:=actualEnvelopeCurvature α T
  have ha0:0<a:=zero_lt_one.trans_le ha
  have hV:ContDiff ℝ 1 v:=(actualBesselWeight_smooth s γ κ τ N).of_le (by simp)
  have hF:ContinuousOn f (Icc a b):=(actualEnvelopePhase_continuous hα δ T).continuousOn
  have hU:ContinuousOn u (Icc a b):=actualEnvelopeSlope_continuousOn α δ T ha0
  have hDU:ContinuousOn du (Icc a b):=actualEnvelopeCurvature_continuousOn α T ha0
  have hS:∀y∈Icc a b,du y≤0:=fun y hy=>actualEnvelopeCurvature_nonpos hα hα1 hT (ha0.trans_le hy.1)
  have H:=actualOscillation_first_weighted hab (show (0:ℝ)<1/2 by norm_num) f u du hF hU hDU
    (fun y hy=>actualEnvelopePhase_hasDeriv α δ T (ha0.trans_le hy.1))
    (fun y hy=>actualEnvelopeSlope_hasDeriv α δ T (ha0.trans_le hy.1))
    hSlope (Or.inr hS) (fun y=>(v y:ℂ)) (fun y=>((deriv v y:ℝ):ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hV.continuous.continuousOn)
    (Complex.continuous_ofReal.comp_continuousOn hV.continuous_deriv_one.continuousOn)
    (fun y _=>(hV.differentiable (by norm_num) y).hasDerivAt.ofReal_comp)
  simp only [Complex.norm_real,Real.norm_eq_abs] at H
  rw [abs_of_pos (show 0<v b from actualBesselWeight_pos s γ κ τ N b)] at H
  have hEnd:v b≤C*a^(-s+ε):=(hBound b (ha.trans hab)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha0 hab (by linarith)) hC.le)
  have hI:=actualBesselWeight_integral_deriv_tail hs hε hεs hC γ κ τ hN ha hab hBound
  change (∫y in a..b,|deriv v y|)≤_ at hI
  change ‖∫y in a..b,(v y:ℂ)*actualPhaseExp f y‖≤_
  refine H.trans ?_
  calc
    _ ≤ (4/(1/2:ℝ))*(C*a^(-s+ε)+C*(|s|+|γ|+|κ|+|τ|)/(s-ε)*a^(-s+ε)):=
      mul_le_mul_of_nonneg_left (add_le_add hEnd hI) (by positivity)
    _ = _:=by ring

theorem actualEnvelope_near_zero {α δ T s ε C N:ℝ}
    (hα:0<α)(hsε:s+ε<1)(hC:0<C)(γ κ τ:ℝ)
    (hBound:∀y∈Ioc (0:ℝ) 1,actualBesselWeight s γ κ τ N y≤C*y^(-s-ε)):
    ‖∫y in (0:ℝ)..1,actualEnvelopeOscillation α δ s γ κ τ N T y‖≤C/(1-s-ε):=by
  have hF:=actualEnvelopeOscillation_continuous hα δ s γ κ τ N T
  have hP:=intervalIntegral.intervalIntegrable_rpow' (r:= -s-ε) (a:=0) (b:=1)
    (by linarith : -1< -s-ε)
  rw [intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H: (∫y in Ioc (0:ℝ) 1,‖actualEnvelopeOscillation α δ s γ κ τ N T y‖)≤
      ∫y in Ioc (0:ℝ) 1,C*y^(-s-ε):=by
    apply integral_mono_ae (hF.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (hP.1.const_mul C)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    unfold actualEnvelopeOscillation
    rw [norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (actualBesselWeight_pos s γ κ τ N y)]
    exact hBound y hy
  refine H.trans_eq ?_
  rw [←intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num),intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)),show -s-ε+1=1-s-ε by ring,Real.one_rpow,Real.zero_rpow (by linarith),sub_zero]
  ring

end
end R532
