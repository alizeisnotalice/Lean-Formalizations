module
public import R532.ActualCrossingRationalMax
public import R532.ActualEndpointStrong
public import R532.ActualAnnularConvolutionYoung

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualCrossingLowSymbol (s S:ℝ)(ξ:ℝ):ℂ:=
  actualCrossingLowCutoff (4*Real.pi*ξ)*((actualJapanese (2*Real.pi*ξ)^(S-s):ℝ):ℂ)

theorem actualCrossingLowSymbol_smooth (s S:ℝ):ContDiff ℝ ∞ (actualCrossingLowSymbol s S):=by
  have hJ:ContDiff ℝ ∞ (fun x=>actualJapanese x^(S-s)):=
    actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')
  exact (actualCrossingLowCutoff_smooth.comp (contDiff_const.mul contDiff_id)).mul
    (Complex.ofRealCLM.contDiff.comp (hJ.comp (contDiff_const.mul contDiff_id)))

theorem actualCrossingLowSymbol_compact (s S:ℝ):HasCompactSupport (actualCrossingLowSymbol s S):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  intro ξ hξ
  have H:|ξ|≤1:=by
    by_contra! hn
    have h:9/5≤|4*Real.pi*ξ|:=by
      rw [abs_mul,abs_of_nonneg (by positivity:0≤4*Real.pi)]
      nlinarith [Real.pi_gt_three,abs_nonneg ξ]
    exact hξ (by unfold actualCrossingLowSymbol;rw [actualCrossingLowCutoff_zero h,zero_mul])
  exact abs_le.mp H

def actualCrossingLowPacket (s S:ℝ)(g:SchwartzMap ℝ ℂ):SchwartzMap ℝ ℂ:=
  𝓕⁻ (((actualCrossingLowSymbol_compact s S).mul_right (f':=((𝓕 g:SchwartzMap ℝ ℂ):ℝ→ℂ))).toSchwartzMap
    ((actualCrossingLowSymbol_smooth s S).mul ((𝓕 g).smooth (⊤:ℕ∞))))

theorem actualCrossingLowPacket_fourier (s S:ℝ)(g:SchwartzMap ℝ ℂ)(ξ:ℝ):
    actualEndpointFourier (actualCrossingLowPacket s S g) ξ=
      actualCrossingLowCutoff (2*ξ)*((actualJapanese ξ^(S-s):ℝ):ℂ)*actualEndpointFourier g ξ:=by
  unfold actualEndpointFourier actualCrossingLowPacket
  rw [fourier_fourierInv_eq]
  change actualCrossingLowSymbol s S (ξ/(2*Real.pi))*_ = _
  unfold actualCrossingLowSymbol
  rw [show 2*Real.pi*(ξ/(2*Real.pi))=ξ by field_simp [Real.pi_ne_zero],
    show 4*Real.pi*(ξ/(2*Real.pi))=2*ξ by field_simp [Real.pi_ne_zero] <;> ring]

theorem actualCrossingLowMultiplier_crosswalk (α s S t x:ℝ)(g:SchwartzMap ℝ ℂ):
    actualCrossingLowMultiplier α s t x g=actualEndpointMultiplier α S 0 0 0 t x (actualCrossingLowPacket s S g):=by
  unfold actualCrossingLowMultiplier actualEndpointMultiplier
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  dsimp only
  rw [actualCrossingLowPacket_fourier]
  unfold actualFractionalPhysicalRayIntegrand actualLogWeight
  simp only [Real.rpow_zero,mul_one,div_one,one_mul]
  have h:((actualJapanese ξ^(-S):ℝ):ℂ)*((actualJapanese ξ^(S-s):ℝ):ℂ)=((actualJapanese ξ^(-s):ℝ):ℂ):=by
    rw [←Complex.ofReal_mul,←Real.rpow_add (zero_lt_one.trans_le (actualJapanese_ge_one ξ))]
    congr 2
    ring
  calc
    _=(((actualJapanese ξ^(-S):ℝ):ℂ)*((actualJapanese ξ^(S-s):ℝ):ℂ))*actualCrossingLowCutoff (2*ξ)*
      actualPhaseExp (fun y=>x*y+t*|y|^α) ξ*actualEndpointFourier g ξ:=by rw [h];ring
    _=_:=by ring

def actualCrossingLowConvolutionKernel (s S:ℝ):SchwartzMap ℝ ℂ:=
  𝓕⁻ ((actualCrossingLowSymbol_compact s S).toSchwartzMap (actualCrossingLowSymbol_smooth s S))

theorem actualCrossingLowPacket_convolution (s S:ℝ)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    actualCrossingLowPacket s S g x=∫y,actualCrossingLowConvolutionKernel s S (x-y)*g y:=by
  let χ:=actualCrossingLowSymbol s S
  let G:LineL2:=g.toLp 2 volume
  have hF:((fun ξ=>χ ξ*(𝓕 G:LineL2) ξ))=ᵐ[volume]
      (fun ξ=>χ ξ*(𝓕 g) ξ):=by
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 g).coeFn_toLp (p:=2) (by norm_num) volume] with ξ hξ
    rw [hξ]
  have hL:=lineSmooth_convolution χ (actualCrossingLowSymbol_compact s S) (actualCrossingLowSymbol_smooth s S) G x
  rw [Real.fourierInv_congr_ae hF] at hL
  have hE:(𝓕⁻ (fun ξ=>χ ξ*(𝓕 g) ξ)) x=actualCrossingLowPacket s S g x:=by
    let Q:SchwartzMap ℝ ℂ:=((actualCrossingLowSymbol_compact s S).mul_right (f':=((𝓕 g:SchwartzMap ℝ ℂ):ℝ→ℂ))).toSchwartzMap ((actualCrossingLowSymbol_smooth s S).mul ((𝓕 g).smooth (⊤:ℕ∞)))
    change (𝓕⁻ (Q:ℝ→ℂ)) x=(𝓕⁻ Q) x
    rw [SchwartzMap.fourierInv_coe]
  rw [hE] at hL
  refine hL.trans ?_
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp (p:=2) (by norm_num) volume] with y hy
  change (𝓕⁻ χ (x-y))*G y=_
  change G y=g y at hy
  rw [hy]
  let Q:SchwartzMap ℝ ℂ:=(actualCrossingLowSymbol_compact s S).toSchwartzMap (actualCrossingLowSymbol_smooth s S)
  change (𝓕⁻ (Q:ℝ→ℂ)) (x-y)*g y=(𝓕⁻ Q) (x-y)*g y
  rw [SchwartzMap.fourierInv_coe]

theorem actualCrossingLowPacket_power {p:ℝ}(hp:1<p)(s S:ℝ)(g:SchwartzMap ℝ ℂ):
    (∫⁻x,‖actualCrossingLowPacket s S g x‖ₑ^p)≤
      (∫⁻x,‖actualCrossingLowConvolutionKernel s S x‖ₑ)^p*(∫⁻x,‖g x‖ₑ^p):=by
  simp_rw [actualCrossingLowPacket_convolution s S g]
  exact lineConvolution_young (actualCrossingLowConvolutionKernel s S) g
    (actualCrossingLowConvolutionKernel s S).continuous.measurable g.continuous.measurable hp

theorem actualCrossingLowPacket_sup {p:ℝ}(hp:1<p)(s S:ℝ)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    ‖actualCrossingLowPacket s S g x‖ₑ≤
      (∫⁻y,‖actualCrossingLowConvolutionKernel s S y‖ₑ^(p/(p-1)))^(1/(p/(p-1)))*
      (∫⁻y,‖g y‖ₑ^p)^(1/p):=by
  let K:=actualCrossingLowConvolutionKernel s S
  let q:=p/(p-1)
  have hpq:p.HolderConjugate q:=(Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  rw [actualCrossingLowPacket_convolution]
  refine (eNorm_integral_le_lintegral_eNorm (μ:=volume) _).trans ?_
  simp only [enorm_mul]
  change (∫⁻y,‖K (x-y)‖ₑ*‖g y‖ₑ)≤_
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm
    (show Continuous (fun y:ℝ=>‖K (x-y)‖ₑ) from K.continuous.eNorm.comp (continuous_const.sub continuous_id)).aemeasurable
    g.continuous.enorm.aemeasurable
  rw [show (∫⁻y,‖K (x-y)‖ₑ^q)=(∫⁻y,‖K y‖ₑ^q) from
    ((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp
      (K.continuous.measurable.enorm.pow_const _)] at H
  exact H

end
end R532
