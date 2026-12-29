module
public import R532.Gliding.CubicObserve

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform LineDeriv
open scoped Classical ENNReal Topology Interval ContDiff SchwartzMap FourierTransform ComplexConjugate
noncomputable section

def cubicDerivativeMultiplier (η:ℝ):ℂ:=((2*Real.pi*η:ℝ):ℂ)*Complex.I

theorem cubicDerivativeMultiplier_temperate:Function.HasTemperateGrowth cubicDerivativeMultiplier:=by
  unfold cubicDerivativeMultiplier
  have H:Function.HasTemperateGrowth (fun η:ℝ=>2*Real.pi*η):=by fun_prop
  exact (Complex.ofRealCLM.hasTemperateGrowth.comp H).mul (by fun_prop)

theorem cubicDerivativeMultiplier_conj (η:ℝ):cubicDerivativeMultiplier (-η)=conj (cubicDerivativeMultiplier η):=by
  unfold cubicDerivativeMultiplier
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast;ring

theorem glideSchwartz_deriv_integral (f:GlideSchwartz)(x:ℝ):
    deriv f x=∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(cubicDerivativeMultiplier η*(𝓕 f) η):=by
  have H:lineDerivOp (1:ℝ) f x=deriv f x:=by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,fderiv_apply_one_eq_deriv]
  rw [← H,SchwartzMap.lineDeriv_eq_fourierMultiplierCLM,SchwartzMap.smul_apply,smul_eq_mul]
  rw [SchwartzMap.fourierMultiplierCLM_apply,glideInverse_integral,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun η=>by
    dsimp only
    have Ht:Function.HasTemperateGrowth (fun z:ℝ=>inner ℝ z 1):=by fun_prop
    rw [SchwartzMap.smulLeftCLM_apply_apply Ht,Complex.real_smul]
    unfold cubicDerivativeMultiplier
    simp only [Real.inner_apply,mul_one]
    push_cast;ring)

def cubicWeightedPositiveDerivative (α s γ κ N lam h δ X σ x:ℝ):ℂ:=
  ((N^s*actualLogWeight 0 γ κ N*N:ℝ):ℂ)*Complex.exp ((cubicCarrier α N X σ 0 x:ℝ)*Complex.I)*
    cubicOscIntegral α lam (cubicLinear α N h X σ 0 x) (cubicQuadratic α N lam σ 0) δ (cubicWeightedDerivAmp lam δ)

theorem cubicWeightedPositiveDerivative_eq {α s γ κ N lam h δ X σ x:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(hδ₁:δ≤1/4)(hhN:h*N=lam):
    cubicPositivePhysical α s γ κ N lam h δ X σ 0 x cubicDerivativeMultiplier=
      cubicWeightedPositiveDerivative α s γ κ N lam h δ X σ x:=by
  unfold cubicPositivePhysical cubicWeightedPositiveDerivative
  rw [cubicSpectrum_integral hN hlam hh hδ hδ₁ hhN]
  unfold cubicOscIntegral
  let K:ℂ:=((N^s*actualLogWeight 0 γ κ N:ℝ):ℂ)
  let E:ℂ:=Complex.exp ((cubicCarrier α N X σ 0 x:ℝ)*Complex.I)
  let A:=fun z=>cubicDerivativeMultiplier (N*(1+z/lam)/(2*Real.pi))*cubicBumpComplex δ z
  let P:=actualPhaseExp (cubicOscPhase α lam (cubicLinear α N h X σ 0 x) (cubicQuadratic α N lam σ 0))
  change K*E*(∫z in -δ..δ,A z*P z)=((N^s*actualLogWeight 0 γ κ N*N:ℝ):ℂ)*E*(∫z in -δ..δ,cubicWeightedDerivAmp lam δ z*P z)
  have hI:(∫z in -δ..δ,A z*P z)=(N:ℂ)*(∫z in -δ..δ,cubicWeightedDerivAmp lam δ z*P z):=by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z hz
    unfold A cubicDerivativeMultiplier cubicWeightedDerivAmp
    dsimp only
    rw [show 2*Real.pi*(N*(1+z/lam)/(2*Real.pi))=N*(1+z/lam) by field_simp]
    push_cast;ring
  rw [hI,Complex.ofReal_mul]
  change K*E*((N:ℂ)*_)=(K*(N:ℂ))*E*_
  ring

theorem cubicWeightedPacket_deriv {α s γ κ N lam h δ X σ x:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(hδ₁:δ≤1/4)(hhN:h*N=lam):
    deriv (cubicWeightedPacket α s γ κ N lam h δ X σ hN hlam hh hδ) x=
      cubicWeightedPositiveDerivative α s γ κ N lam h δ X σ x+
      conj (cubicWeightedPositiveDerivative α s γ κ N lam h δ X σ x):=by
  rw [glideSchwartz_deriv_integral,cubicWeightedPacket_fourier]
  simp only [cubicSymSpectrum_apply]
  have H:=cubicMirror_integral (α:=α) (s:=s) (γ:=γ) (κ:=κ) (N:=N) (lam:=lam) (h:=h) (δ:=δ)
      (X:=X) (σ:=σ) (t:=0) (x:=x) hN hlam hh hδ cubicDerivativeMultiplier cubicDerivativeMultiplier_temperate cubicDerivativeMultiplier_conj
  simp only [glidePhase,zero_mul,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,neg_zero] at H
  rw [H,cubicWeightedPositiveDerivative_eq hN hlam hh hδ hδ₁ hhN]

end
end R532
