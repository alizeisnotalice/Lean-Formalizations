module
public import R532.Gliding.CubicSpectrum

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology Interval ContDiff SchwartzMap FourierTransform
noncomputable section

def cubicCarrier (α N X σ t x:ℝ):ℝ:=N*(x-X)+(t-σ)*N^α
def cubicLinear (α N h X σ t x:ℝ):ℝ:=(x-X+cubicPacketV α N*(t-σ))/h
def cubicQuadratic (α N lam σ t:ℝ):ℝ:=(t-σ)*N^α/lam^2

theorem cubicPhase_split {α N lam h X σ t x z:ℝ}(hN:0<N)(hlam:0<lam)(hh:0<h)(hhN:h*N=lam)(hz:0<1+z/lam):
    N*(1+z/lam)*(x-X)+(t-σ)*(N*(1+z/lam))^α=
      cubicCarrier α N X σ t x+cubicOscPhase α lam (cubicLinear α N h X σ t x) (cubicQuadratic α N lam σ t) z:=by
  unfold cubicCarrier cubicOscPhase cubicLinear cubicQuadratic cubicPacketV cubicPacketPhase
  rw [Real.mul_rpow hN.le hz.le]
  have hP:N^(α-1)*N=N^α:=by
    conv_lhs=>rhs;rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN,show α-1+1=α by ring]
  have hV:N^(α-1)=N^α/N:=by
    apply (eq_div_iff hN.ne').mpr
    exact hP
  rw [hV,← hhN]
  field_simp [hN.ne',hh.ne'] <;> ring

theorem cubicScaleCoordinate_inverse {N lam h z:ℝ}(hN:0<N)(hlam:0<lam)(hh:0<h)(hhN:h*N=lam):
    cubicScaleCoordinate N h (N*(1+z/lam)/(2*Real.pi))=z:=by
  unfold cubicScaleCoordinate
  rw [← hhN]
  field_simp [Real.pi_ne_zero,hN.ne',hh.ne'] <;> ring

theorem cubicScaleCoordinate_argument {N lam h η:ℝ}(hN:0<N)(hlam:0<lam)(hh:0<h)(hhN:h*N=lam):
    N*(1+cubicScaleCoordinate N h η/lam)=2*Real.pi*η:=by
  unfold cubicScaleCoordinate
  rw [← hhN]
  field_simp [hN.ne',hh.ne'] <;> ring

theorem cubicRawFactor_symbol {s γ κ N lam z:ℝ}(hN:0<N):
    cubicRawFactor s γ κ N lam z=
      ((N^s*actualLogWeight 0 γ κ N:ℝ):ℂ)*glidePaperSymbol (-s) 0 (-γ) (-κ) (N*(1+z/lam)/(2*Real.pi)):=by
  unfold cubicRawFactor glideNormalizedAmplitude
  rw [Complex.ofReal_mul,glidePowerAmplitude_symbol]

theorem cubicSpectrum_integral {α s γ κ N lam h δ X σ t x:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(hδ₁:δ≤1/4)(hhN:h*N=lam)
    (m:ℝ→ℂ):
    ∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
      (glidePhase α t η*m η*cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η)=
      ((N^s*actualLogWeight 0 γ κ N:ℝ):ℂ)*Complex.exp ((cubicCarrier α N X σ t x:ℝ)*Complex.I)*
      cubicOscIntegral α lam (cubicLinear α N h X σ t x) (cubicQuadratic α N lam σ t) δ
        (fun z=>m (N*(1+z/lam)/(2*Real.pi))*cubicBumpComplex δ z):=by
  let A:=fun z=>m (N*(1+z/lam)/(2*Real.pi))*cubicBumpComplex δ z
  let F:=fun z=>A z*actualPhaseExp (cubicOscPhase α lam (cubicLinear α N h X σ t x) (cubicQuadratic α N lam σ t)) z
  let E:=Complex.exp ((cubicCarrier α N X σ t x:ℝ)*Complex.I)
  let K:=N^s*actualLogWeight 0 γ κ N
  let k:=2*Real.pi*h
  have hk:0<k:=by unfold k;positivity
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  have hEq:(fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
      (glidePhase α t η*m η*cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η))=
      fun η=>((k*K:ℝ):ℂ)*E*F (k*η-h*N):=by
    funext η
    have hCoord:k*η-h*N=cubicScaleCoordinate N h η:=by unfold k cubicScaleCoordinate;ring
    rw [hCoord,cubicPositiveSpectrum_phase hN hlam hh hδ hδ₁ hhN]
    by_cases hz:δ≤|cubicScaleCoordinate N h η|
    · have hZero:cubicBumpComplex δ (cubicScaleCoordinate N h η)=0:=by simp [cubicBumpComplex,cubicBump_zero hδ hz]
      rw [hZero];unfold F A;rw [hZero];simp
    · let z:=cubicScaleCoordinate N h η
      have hz':|z|≤1/4:=(lt_of_not_ge hz).le.trans hδ₁
      have hz₀:0<1+z/lam:=(by norm_num : (0:ℝ)<1/2).trans_le (cubicPacketSmall_base hlam (hz'.trans (by norm_num))).1
      have hArg:N*(1+z/lam)=2*Real.pi*η:=cubicScaleCoordinate_argument hN hlam₀ hh hhN
      have hP:0<2*Real.pi*η:=hArg ▸ mul_pos hN hz₀
      have hη:N*(1+z/lam)/(2*Real.pi)=η:=by rw [hArg];field_simp
      have hPhase:=cubicPhase_split hN hlam₀ hh hhN hz₀ (α:=α) (X:=X) (σ:=σ) (t:=t) (x:=x)
      rw [hArg] at hPhase
      change Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(glidePhase α t η*m η*
        (((2*Real.pi*h*N^s*actualLogWeight 0 γ κ N:ℝ):ℂ)*cubicBumpComplex δ z*
        Complex.exp ((-X*(2*Real.pi*η)-σ*|2*Real.pi*η| ^α:ℝ)*Complex.I)))=_ 
      unfold glidePhase F A actualPhaseExp E
      rw [abs_of_pos hP,hη]
      have hExp:Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
          Complex.exp ((t*|2*Real.pi*η| ^α:ℝ)*Complex.I)*
          Complex.exp ((-X*(2*Real.pi*η)-σ*|2*Real.pi*η| ^α:ℝ)*Complex.I)=
        Complex.exp ((cubicCarrier α N X σ t x:ℝ)*Complex.I)*
          Complex.exp ((cubicOscPhase α lam (cubicLinear α N h X σ t x) (cubicQuadratic α N lam σ t) z:ℝ)*Complex.I):=by
        rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,abs_of_pos hP]
        congr 1
        have H:(2*Real.pi*η*x+t*(2*Real.pi*η)^α+(-X*(2*Real.pi*η)-σ*(2*Real.pi*η)^α))=
          cubicCarrier α N X σ t x+cubicOscPhase α lam (cubicLinear α N h X σ t x) (cubicQuadratic α N lam σ t) z:=by
          rw [← hPhase];ring
        have HC:=congrArg (fun a:ℝ=> (a:ℂ)*Complex.I) H
        push_cast at HC ⊢
        linear_combination HC
      rw [abs_of_pos hP] at hExp
      rw [show ((2*Real.pi*h*N^s*actualLogWeight 0 γ κ N:ℝ):ℂ)=((k*K:ℝ):ℂ) by unfold k K;push_cast;ring]
      change _=((k*K:ℝ):ℂ)*Complex.exp ((cubicCarrier α N X σ t x:ℝ)*Complex.I)*
        (m η*cubicBumpComplex δ z*Complex.exp ((cubicOscPhase α lam (cubicLinear α N h X σ t x) (cubicQuadratic α N lam σ t) z:ℝ)*Complex.I))
      calc
        _=((k*K:ℝ):ℂ)*m η*cubicBumpComplex δ z*(Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
          Complex.exp ((t*(2*Real.pi*η)^α:ℝ)*Complex.I)*Complex.exp ((-X*(2*Real.pi*η)-σ*(2*Real.pi*η)^α:ℝ)*Complex.I)):=by ring
        _=_:=by rw [hExp];ring
  rw [hEq,integral_const_mul]
  have hInt:(∫η,F (k*η-h*N))=k⁻¹ • ∫z,F z:=by
    have H:=Measure.integral_comp_mul_left (fun z=>F (z-h*N)) k
    rw [abs_of_pos (inv_pos.mpr hk)] at H
    have H':(∫z,F (z-h*N))=∫z,F z:=by simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ:=volume) F (-(h*N))
    exact H.trans (congrArg (fun a:ℂ=>k⁻¹ • a) H')
  rw [hInt,Complex.real_smul]
  have hSupp:Function.support F⊆Set.Ioc (-δ) δ:=by
    intro z hz
    by_contra! H
    have hZ:δ≤|z|:=by by_contra! h';exact H ⟨(abs_lt.mp h').1,(abs_lt.mp h').2.le⟩
    exact hz (by unfold F A cubicBumpComplex;rw [cubicBump_zero hδ hZ,Complex.ofReal_zero,mul_zero,zero_mul])
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hSupp]
  let J:=∫z in -δ..δ,F z
  change (((k*K:ℝ):ℂ)*E)*(((k⁻¹:ℝ):ℂ)*J)=(K:ℂ)*E*J
  have hkc:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  push_cast
  field_simp
  <;> ring

end
end R532
