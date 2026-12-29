module
public import R532.Gliding.CubicRealPacket

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology Interval ContDiff SchwartzMap FourierTransform ComplexConjugate
noncomputable section

def cubicPositivePhysical (α s γ κ N lam h δ X σ t x:ℝ)(m:ℝ→ℂ):ℂ:=
  ∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
      (glidePhase α t η*m η*cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η)

theorem cubicPositivePhysical_integrable {α s γ κ N lam h δ X σ t x:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)
    (m:ℝ→ℂ)(hm:m.HasTemperateGrowth):
    Integrable (fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
      (glidePhase α t η*m η*cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η)):=by
  let F:=SchwartzMap.smulLeftCLM ℂ m (cubicPositiveSpectrum α s γ κ N lam h δ X σ hN hlam hh hδ)
  have H:(fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
      (glidePhase α t η*m η*cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η))=
      fun η=>F η*(glidePhase α t η*Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)):=by
    funext η;unfold F
    rw [SchwartzMap.smulLeftCLM_apply_apply hm,smul_eq_mul,cubicPositiveSpectrum_apply]
    ring
  rw [H]
  apply F.integrable.mul_bdd (c:=1)
  · exact ((glidePhase_measurable α t).mul (by fun_prop)).aestronglyMeasurable
  · exact ae_of_all _ (fun η=>by rw [norm_mul,glidePhase_norm,Complex.norm_exp];simp)

theorem glidePhase_reverse_conj (α t η:ℝ):glidePhase α t (-η)=conj (glidePhase α (-t) η):=by
  unfold glidePhase
  rw [← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,abs_neg,neg_mul,neg_neg]
  congr 1
  push_cast;ring

theorem cubicMirror_integral {α s γ κ N lam h δ X σ t x:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(m:ℝ→ℂ)(hm:m.HasTemperateGrowth)
    (hMirror:∀η,m (-η)=conj (m η)):
    ∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
      (glidePhase α t η*m η*cubicSymSpectrumFn α s γ κ N lam h δ X σ η)=
      cubicPositivePhysical α s γ κ N lam h δ X σ t x m+
        conj (cubicPositivePhysical α s γ κ N lam h δ X σ (-t) x m):=by
  let F:=fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
    (glidePhase α t η*m η*cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η)
  let G:=fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
    (glidePhase α (-t) η*m η*cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η)
  have hG:Integrable G:=cubicPositivePhysical_integrable hN hlam hh hδ m hm
  have hF:Integrable F:=cubicPositivePhysical_integrable hN hlam hh hδ m hm
  have hGneg:Integrable (fun η=>G (-η)):=by
    have HM:Integrable G (Measure.map (fun z:ℝ=> -z) volume):=by rw [Measure.map_neg_eq_self];exact hG
    exact HM.comp_measurable measurable_neg
  have hGc:Integrable (fun η=>conj (G (-η))):=Complex.conjCLE.toContinuousLinearMap.integrable_comp hGneg
  have hEq:(fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
    (glidePhase α t η*m η*cubicSymSpectrumFn α s γ κ N lam h δ X σ η))=
    fun η=>F η+conj (G (-η)):=by
    funext η
    have hP:conj (glidePhase α (-t) (-η))=glidePhase α t η:=by
      rw [glidePhase_reverse_conj,neg_neg,Complex.conj_conj]
    unfold F G cubicSymSpectrumFn
    rw [map_mul,map_mul,map_mul,hP,hMirror,Complex.conj_conj,← Complex.exp_conj]
    have hExp:conj ((2*Real.pi*(-η)*x:ℝ)*Complex.I)=((2*Real.pi*η*x:ℝ)*Complex.I):=by simp only [map_mul,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
    rw [hExp];ring
  rw [hEq,integral_add hF hGc,integral_conj,integral_neg_eq_self]
  rfl

def cubicRawPositiveObserve (α s γ κ N lam h δ X σ t x:ℝ):ℂ:=
  Complex.exp ((cubicCarrier α N X σ t x:ℝ)*Complex.I)*
    cubicOscIntegral α lam (cubicLinear α N h X σ t x) (cubicQuadratic α N lam σ t) δ (cubicRawAmplitude s γ κ N lam δ)

def cubicWeightedPositiveObserve (α s γ κ N lam h δ X σ t x:ℝ):ℂ:=
  ((N^s*actualLogWeight 0 γ κ N:ℝ):ℂ)*Complex.exp ((cubicCarrier α N X σ t x:ℝ)*Complex.I)*
    cubicOscIntegral α lam (cubicLinear α N h X σ t x) (cubicQuadratic α N lam σ t) δ (cubicBumpComplex δ)

theorem cubicRawPositiveObserve_eq {α s γ κ N lam h δ X σ t x:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(hδ₁:δ≤1/4)(hhN:h*N=lam):
    cubicPositivePhysical α s γ κ N lam h δ X σ t x (glidePaperSymbol (-s) 0 (-γ) (-κ))=
      cubicRawPositiveObserve α s γ κ N lam h δ X σ t x:=by
  unfold cubicPositivePhysical cubicRawPositiveObserve
  rw [cubicSpectrum_integral hN hlam hh hδ hδ₁ hhN]
  let K:ℂ:=((N^s*actualLogWeight 0 γ κ N:ℝ):ℂ)
  let E:ℂ:=Complex.exp ((cubicCarrier α N X σ t x:ℝ)*Complex.I)
  let A:=fun z=>glidePaperSymbol (-s) 0 (-γ) (-κ) (N*(1+z/lam)/(2*Real.pi))*cubicBumpComplex δ z
  let P:=actualPhaseExp (cubicOscPhase α lam (cubicLinear α N h X σ t x) (cubicQuadratic α N lam σ t))
  change K*E*(∫z in -δ..δ,A z*P z)=E*(∫z in -δ..δ,cubicRawAmplitude s γ κ N lam δ z*P z)
  rw [show K*E*(∫z in -δ..δ,A z*P z)=E*(K*(∫z in -δ..δ,A z*P z)) by ring,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  unfold A cubicRawAmplitude K
  dsimp only
  rw [cubicRawFactor_symbol hN]
  ring

theorem cubicWeightedPositiveObserve_eq {α s γ κ N lam h δ X σ t x:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(hδ₁:δ≤1/4)(hhN:h*N=lam):
    cubicPositivePhysical α s γ κ N lam h δ X σ t x (fun _=>1)=
      cubicWeightedPositiveObserve α s γ κ N lam h δ X σ t x:=by
  unfold cubicPositivePhysical cubicWeightedPositiveObserve
  rw [cubicSpectrum_integral hN hlam hh hδ hδ₁ hhN]
  simp only [one_mul]

theorem cubicRawPacket_observe {α s γ κ N lam h δ X σ t x:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(hδ₁:δ≤1/4)(hhN:h*N=lam):
    glideObserve α t (cubicRawPacket α s γ κ N lam h δ X σ hN hlam hh hδ) x=
      cubicRawPositiveObserve α s γ κ N lam h δ X σ t x+conj (cubicRawPositiveObserve α s γ κ N lam h δ X σ (-t) x):=by
  unfold glideObserve glideWaveFourier
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply,real_inner_comm,smul_eq_mul,cubicRawPacket_fourier]
  have HE:(fun η=>Complex.exp ((↑(2*Real.pi*(x*η)):ℂ)*Complex.I)*
    (glidePhase α t η*(glidePaperSymbol (-s) 0 (-γ) (-κ) η*cubicSymSpectrumFn α s γ κ N lam h δ X σ η)))=
      fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(glidePhase α t η*glidePaperSymbol (-s) 0 (-γ) (-κ) η*cubicSymSpectrumFn α s γ κ N lam h δ X σ η):=by
    funext η
    rw [show 2*Real.pi*(x*η)=2*Real.pi*η*x by ring];ring
  rw [HE,cubicMirror_integral hN hlam hh hδ _ (glidePaperSymbol_temperate _ _ _ _) (glidePaperSymbol_conj _ _ _ _),
    cubicRawPositiveObserve_eq hN hlam hh hδ hδ₁ hhN,cubicRawPositiveObserve_eq hN hlam hh hδ hδ₁ hhN]

theorem cubicWeightedPacket_apply {α s γ κ N lam h δ X σ x:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(hδ₁:δ≤1/4)(hhN:h*N=lam):
    cubicWeightedPacket α s γ κ N lam h δ X σ hN hlam hh hδ x=
      cubicWeightedPositiveObserve α s γ κ N lam h δ X σ 0 x+conj (cubicWeightedPositiveObserve α s γ κ N lam h δ X σ 0 x):=by
  unfold cubicWeightedPacket
  rw [glideInverse_integral]
  simp only [cubicSymSpectrum_apply]
  have H:=cubicMirror_integral (α:=α) (s:=s) (γ:=γ) (κ:=κ) (N:=N) (lam:=lam) (h:=h) (δ:=δ)
      (X:=X) (σ:=σ) (t:=0) (x:=x) hN hlam hh hδ (fun _=>1) (by fun_prop) (fun _=>by simp)
  simp only [glidePhase,zero_mul,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,neg_zero] at H
  rw [H,cubicWeightedPositiveObserve_eq hN hlam hh hδ hδ₁ hhN]

end
end R532
