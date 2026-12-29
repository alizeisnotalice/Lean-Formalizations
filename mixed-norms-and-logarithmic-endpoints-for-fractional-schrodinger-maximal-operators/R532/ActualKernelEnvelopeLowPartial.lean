module
public import R532.ActualKernelEnvelopeNonstationary

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualEnvelope_near_zero_partial {α δ T s ε C N R:ℝ}
    (hα:0<α)(hsε:s+ε<1)(hC:0<C)(γ κ τ:ℝ)(hR:0≤R)(hR1:R≤1)
    (hBound:∀y∈Ioc (0:ℝ) R,actualBesselWeight s γ κ τ N y≤C*y^(-s-ε)):
    ‖∫y in (0:ℝ)..R,actualEnvelopeOscillation α δ s γ κ τ N T y‖≤C/(1-s-ε):=by
  have hF:=actualEnvelopeOscillation_continuous hα δ s γ κ τ N T
  have hP:=intervalIntegral.intervalIntegrable_rpow' (r:= -s-ε) (a:=0) (b:=R)
    (by linarith : -1< -s-ε)
  rw [intervalIntegral.integral_of_le hR]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H: (∫y in Ioc (0:ℝ) R,‖actualEnvelopeOscillation α δ s γ κ τ N T y‖)≤
      ∫y in Ioc (0:ℝ) R,C*y^(-s-ε):=by
    apply integral_mono_ae (hF.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (hP.1.const_mul C)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    unfold actualEnvelopeOscillation
    rw [norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (actualBesselWeight_pos s γ κ τ N y)]
    exact hBound y hy
  refine H.trans ?_
  rw [←intervalIntegral.integral_of_le hR,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)),show -s-ε+1=1-s-ε by ring,Real.zero_rpow (by linarith),sub_zero]
  have hP:R^(1-s-ε)≤1:=Real.rpow_le_one hR hR1 (by linarith)
  calc
    _≤C*(1/(1-s-ε)):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hP (by linarith)) hC.le
    _=_:=by ring

end
end R532
