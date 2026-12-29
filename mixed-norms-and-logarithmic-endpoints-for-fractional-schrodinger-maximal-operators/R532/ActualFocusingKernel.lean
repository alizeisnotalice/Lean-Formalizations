module
public import R532.ActualCrossingStrongFinal
public import R532.ActualMixedPacketBasic

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Squaring the real smooth outer cutoff keeps it identically one on
the actual dyadic packet support, and makes the literal TT* kernel
available as the actual one-factor evolution kernel. -/
def actualFocusingCutoff:=actualCutoffSquare actualCrossingOuterCutoff

theorem actualFocusingCutoff_smooth:ContDiff ℝ ∞ actualFocusingCutoff:=
  actualCutoffSquare_smooth _ actualCrossingOuterCutoff_smooth

theorem actualFocusingCutoff_support:tsupport actualFocusingCutoff⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}:=by
  intro ξ hξ
  exact actualCrossingOuterCutoff_support (not_not.mp (fun hn=>actualCutoffSquare_notMem hn hξ))

theorem actualFocusingCutoff_product (ξ:ℝ):
    actualFocusingCutoff ξ*actualCrossingDyadicCutoff ξ=actualCrossingDyadicCutoff ξ:=by
  by_cases hz:actualCrossingDyadicCutoff ξ=0
  · rw [hz,mul_zero]
  · rw [actualFocusingCutoff,actualCutoffSquare,actualCrossingOuterCutoff_one (actualCrossingDyadicCutoff_nonzero hz)]
    simp

def actualFocusingSymbol (α N t:ℝ)(ξ:ℝ):ℂ:=
  actualFocusingCutoff (2*Real.pi*ξ/N)*actualPhaseExp (fun v=>t*|2*Real.pi*v|^α) ξ

theorem actualFocusingSymbol_smooth (α N t:ℝ):ContDiff ℝ ∞ (actualFocusingSymbol α N t):=by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ:ξ=0
  · subst ξ
    have hA:∀ᶠ y:ℝ in 𝓝 0,|2*Real.pi*y/N|<1/2:=by
      apply (isOpen_lt ((continuous_const.mul continuous_id).div_const N).abs continuous_const).mem_nhds
      simp
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [hA] with y hy
    have hz:actualFocusingCutoff (2*Real.pi*y/N)=0:=by
      by_contra H
      exact not_le_of_gt hy (actualFocusingCutoff_support (subset_closure H)).1
    simp [actualFocusingSymbol,hz]
  · have H:ContDiffAt ℝ ∞ (fun v:ℝ=>2*Real.pi*v) ξ:=(contDiff_const.mul contDiff_id).contDiffAt
    have Habs:ContDiffAt ℝ ∞ (fun v:ℝ=>|2*Real.pi*v|) ξ:=(contDiffAt_abs (mul_ne_zero Real.two_pi_pos.ne' hξ)).comp ξ H
    have Hp:ContDiffAt ℝ ∞ (fun v:ℝ=>|2*Real.pi*v|^α) ξ:=by
      have hP:ContDiffAt ℝ ∞ (fun x:ℝ=>x^α) |2*Real.pi*ξ|:=Real.contDiffAt_rpow_const_of_ne (abs_ne_zero.mpr (mul_ne_zero Real.two_pi_pos.ne' hξ))
      exact hP.comp ξ Habs
    unfold actualFocusingSymbol actualPhaseExp
    exact (actualFocusingCutoff_smooth.contDiffAt.comp ξ (H.div_const N)).mul
      (Complex.contDiff_exp.contDiffAt.comp ξ ((Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (contDiffAt_const.mul Hp)).mul contDiffAt_const))

theorem actualFocusingSymbol_compact {N:ℝ}(hN:0<N)(α t:ℝ):HasCompactSupport (actualFocusingSymbol α N t):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -2*N) (b:=2*N))
  intro ξ hξ
  have hN':actualFocusingCutoff (2*Real.pi*ξ/N)≠0:=by
    intro hz;exact hξ (by simp [actualFocusingSymbol,hz])
  have H:= (actualFocusingCutoff_support (subset_closure hN')).2
  rw [abs_div,abs_of_pos hN,abs_mul,abs_of_pos Real.two_pi_pos] at H
  have H':2*Real.pi*|ξ|≤2*N:=(div_le_iff₀ hN).mp H
  have hA:|ξ|≤2*Real.pi*|ξ|:=le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  obtain ⟨ha,hb⟩:=abs_le.mp (hA.trans H')
  exact ⟨by linarith,hb⟩

def actualFocusingKernel {N:ℝ}(hN:0<N)(α t:ℝ):SchwartzMap ℝ ℂ:=
  𝓕⁻ ((actualFocusingSymbol_compact hN α t).toSchwartzMap (actualFocusingSymbol_smooth α N t))

theorem actualFocusingKernel_integral {N:ℝ}(hN:0<N)(α t z:ℝ):
    actualFocusingKernel hN α t z=
    ((N/(2*Real.pi):ℝ):ℂ)*(∫ξ,actualFractionalIntegrand α actualCrossingOuterCutoff (N*z) (N^α*t) ξ):=by
  let Q:SchwartzMap ℝ ℂ:=(actualFocusingSymbol_compact hN α t).toSchwartzMap (actualFocusingSymbol_smooth α N t)
  change (𝓕⁻ Q) z=_
  rw [lineFourierInv_integral]
  let G:=actualFractionalIntegrand α actualCrossingOuterCutoff (N*z) (N^α*t)
  have he:(fun ξ=>linePhase ξ z*Q ξ)=fun ξ=>G ((2*Real.pi/N)*ξ+0):=by
    funext ξ
    change linePhase ξ z*actualFocusingSymbol α N t ξ=_
    unfold linePhase actualFocusingSymbol actualFocusingCutoff G actualFractionalIntegrand actualPhaseExp
    dsimp only
    rw [add_zero]
    have harg:2*Real.pi*ξ/N=(2*Real.pi/N)*ξ:=by ring
    rw [harg]
    have h' : |(2*Real.pi/N)*ξ|^α=N^(-α)*|2*Real.pi*ξ|^α:=by
      rw [show (2*Real.pi/N)*ξ=N^(-1:ℝ)*(2*Real.pi*ξ) by rw [Real.rpow_neg_one];ring,
        abs_mul,abs_of_nonneg (Real.rpow_nonneg hN.le _),Real.mul_rpow (Real.rpow_nonneg hN.le _) (abs_nonneg _),←Real.rpow_mul hN.le]
      ring_nf
    have hn:N^α*N^(-α)=1:=by rw [←Real.rpow_add hN,add_neg_cancel,Real.rpow_zero]
    have hp:N*z*((2*Real.pi/N)*ξ)+N^α*t*|(2*Real.pi/N)*ξ|^α=2*Real.pi*ξ*z+t*|2*Real.pi*ξ|^α:=by
      rw [h',show N*z*((2*Real.pi/N)*ξ)=2*Real.pi*ξ*z by field_simp [hN.ne'] <;> ring,
        show N^α*t*(N^(-α)*|2*Real.pi*ξ|^α)=(N^α*N^(-α))*(t*|2*Real.pi*ξ|^α) by ring,hn,one_mul]
    rw [hp,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring
  rw [he,actualMixedIntegral_affine G (div_pos Real.two_pi_pos hN) 0]
  change ((2*Real.pi/N:ℝ):ℂ)⁻¹*(∫ξ,G ξ)=_
  rw [←Complex.ofReal_inv,inv_div]


theorem actualFocusingKernel_convolution {N:ℝ}(hN:0<N)(α t:ℝ)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    actualPhysicalAnnularOperator α N (fun _=>t) actualFocusingCutoff g x=
      ∫y,actualFocusingKernel hN α t (x-y)*g y:=by
  let G:LineL2:=g.toLp 2 volume
  let χ:=actualFocusingSymbol α N t
  have H:=lineSmooth_convolution χ (actualFocusingSymbol_compact hN α t) (actualFocusingSymbol_smooth α N t) G x
  have hF:(fun ξ=>χ ξ*(𝓕 G:LineL2) ξ)=ᵐ[volume](fun ξ=>χ ξ*(𝓕 g) ξ):=by
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 g).coeFn_toLp (p:=2) (by norm_num) volume] with ξ hξ
    rw [hξ]
  rw [Real.fourierInv_congr_ae hF] at H
  have hOp:actualPhysicalAnnularOperator α N (fun _=>t) actualFocusingCutoff g x=
      (𝓕⁻ (fun ξ=>χ ξ*(𝓕 g) ξ)) x:=by
    rw [lineFourierInv_function,actualPhysicalAnnularOperator]
    let F:=fun ξ=>actualFocusingCutoff (ξ/N)*Complex.exp (Complex.I*((x*ξ+t*|ξ|^α:ℝ):ℂ))*actualEndpointFourier g ξ
    have he:(fun ξ=>linePhase ξ x*(χ ξ*(𝓕 g) ξ))=(fun ξ=>F (2*Real.pi*ξ+0)):=by
      funext ξ;unfold F linePhase χ actualFocusingSymbol actualPhaseExp actualEndpointFourier
      rw [add_zero,show 2*Real.pi*ξ/(2*Real.pi)=ξ by field_simp [Real.pi_ne_zero],mul_comm Complex.I,Complex.ofReal_add,add_mul,Complex.exp_add]
      rw [show x*(2*Real.pi*ξ)=2*Real.pi*ξ*x by ring]
      ring
    rw [he,actualMixedIntegral_affine F Real.two_pi_pos 0]
    change (∫ξ,F ξ)/(2*(Real.pi:ℂ))=_
    rw [Complex.ofReal_mul]
    norm_num [div_eq_mul_inv,mul_comm]
  rw [hOp,H]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp (p:=2) (by norm_num) volume] with y hy
  change G y=g y at hy
  rw [hy]
  let Q:SchwartzMap ℝ ℂ:=(actualFocusingSymbol_compact hN α t).toSchwartzMap (actualFocusingSymbol_smooth α N t)
  change (𝓕⁻ (Q:ℝ→ℂ)) (x-y)*g y=(𝓕⁻ Q) (x-y)*g y
  rw [SchwartzMap.fourierInv_coe]

end
end R532
