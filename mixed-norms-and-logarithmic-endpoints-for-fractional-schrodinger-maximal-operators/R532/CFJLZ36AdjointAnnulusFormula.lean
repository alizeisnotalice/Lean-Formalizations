module
public import R532.CFJLZ36AdjointInverseL2
public import R532.CFJLZ36.KernelIntegral

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap Interval
noncomputable section
set_option maxHeartbeats 4000000

def truncatedAdjointAmplitude (χ:ℝ→ℝ)(s N η:ℝ):ℂ:=
  (χ (2*Real.pi*η/N):ℂ)*((actualJapanese (2*Real.pi*η)^(-s):ℝ):ℂ)

theorem truncatedAdjointAmplitude_continuous {χ:ℝ→ℝ}(hχ:Continuous χ)(s N:ℝ):Continuous (truncatedAdjointAmplitude χ s N):=by
  unfold truncatedAdjointAmplitude
  have hJ:Continuous (fun η:ℝ=>actualJapanese (2*Real.pi*η)^(-s)):=
    ((actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')).continuous).comp
      (continuous_const.mul continuous_id)
  exact (Complex.continuous_ofReal.comp (hχ.comp ((continuous_const.mul continuous_id).div_const _))).mul
    (Complex.continuous_ofReal.comp hJ)

theorem truncatedAdjointAmplitude_support {χ:ℝ→ℝ}(h0:∀x,3 < |x|→χ x=0)(s:ℝ){N:ℝ}(hN:0<N):
    Function.support (truncatedAdjointAmplitude χ s N)⊆Icc (-4*N) (4*N):=by
  intro η hη
  by_contra h
  have hη':4*N < |η|:=by
    by_contra h'
    apply h
    obtain ⟨h1,h2⟩:=abs_le.mp (le_of_not_gt h')
    exact ⟨by linarith, h2⟩
  have hπ:1 < 2*Real.pi:=by linarith [Real.pi_gt_three]
  have hbig:3 < |2*Real.pi*η/N|:=by
    rw [abs_div,abs_of_pos hN,abs_mul,abs_of_pos (by positivity:0<2*Real.pi)]
    apply (lt_div_iff₀ hN).mpr
    have H:=mul_lt_mul_of_pos_right hπ (show 0 < |η| by linarith)
    simp only [one_mul] at H
    linarith
  exact hη (by simp [truncatedAdjointAmplitude,h0 _ hbig])

theorem truncatedAdjointAmplitude_integrable {χ:ℝ→ℝ}(hχ:Continuous χ)(h0:∀x,3 < |x|→χ x=0)(s:ℝ){N:ℝ}(hN:0<N):
    Integrable (truncatedAdjointAmplitude χ s N):=
  (truncatedAdjointAmplitude_continuous hχ s N).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (truncatedAdjointAmplitude_support h0 s hN))

theorem truncatedKernel_inverse {χ:ℝ→ℝ}(h0:∀x,3 < |x|→χ x=0)(α s:ℝ){N:ℝ}(hN:0<N)(t x:ℝ):
    actualSmoothTruncatedKernel χ 4 N α s 0 0 0 t x=
      ∫η,truncatedAdjointAmplitude χ s N η*Complex.exp (((2*Real.pi*η)*x+t*|2*Real.pi*η|^α:ℝ)*Complex.I):=by
  unfold actualSmoothTruncatedKernel
  let F:=fun ξ:ℝ=>(χ (ξ/N):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ
  have hπ:0<2*Real.pi:=by positivity
  change (∫ξ in -(N*4)..N*4,F ξ)/(2*(Real.pi:ℂ))=_
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hFull:(∫ξ in Ioc (-(N*4)) (N*4),F ξ)=∫ξ,F ξ:=by
    rw [←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ (fun ξ=>by
      by_cases hξ:ξ∈Ioc (-(N*4)) (N*4)
      · rw [indicator_of_mem hξ]
      · rw [indicator_of_notMem hξ]
        have hh:3 < |ξ/N|:=by
          rw [abs_div,abs_of_pos hN]
          apply (lt_div_iff₀ hN).mpr
          by_contra h'
          apply hξ
          obtain ⟨h1,h2⟩:=abs_le.mp (le_of_not_gt h')
          exact ⟨by linarith,by linarith⟩
        simp [F,h0 _ hh])
  rw [hFull]
  calc
    _=∫η,F ((2*Real.pi)*η):=by
      rw [Measure.integral_comp_mul_left F,abs_of_pos (inv_pos.mpr hπ),Complex.real_smul]
      push_cast
      ring
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ (fun η=>by
        unfold F truncatedAdjointAmplitude actualFractionalPhysicalRayIntegrand actualPhaseExp actualLogWeight
        dsimp only
        simp only [Real.rpow_zero,mul_one,div_one,one_mul]
        rw [←mul_assoc]
        congr 1
        congr 1
        push_cast
        ring)

def truncatedAdjointSpectrum (χ:ℝ→ℝ)(α s σ N:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):ℂ:=
  ((N^(s-σ):ℝ):ℂ)*truncatedAdjointAmplitude χ s N η*adjointRaw α T g η

theorem truncatedAdjointSpectrum_continuous {χ:ℝ→ℝ}(hχ:Continuous χ){α:ℝ}(hα:0<α)(s σ N:ℝ)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    Continuous (truncatedAdjointSpectrum χ α s σ N T g):=
  (continuous_const.mul (truncatedAdjointAmplitude_continuous hχ s N)).mul (adjointRaw_continuous hα hT hg hI)

theorem truncatedAdjointSpectrum_compact {χ:ℝ→ℝ}(h0:∀x,3 < |x|→χ x=0)(α s σ:ℝ){N:ℝ}(hN:0<N)(T:ℝ→ℝ)(g:ℝ→ℂ):
    HasCompactSupport (truncatedAdjointSpectrum χ α s σ N T g):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -4*N) (b:=4*N))
  intro η hη
  apply truncatedAdjointAmplitude_support h0 s hN
  intro h0
  apply hη
  simp [truncatedAdjointSpectrum,h0]

theorem truncatedAdjointSpectrum_mem {χ:ℝ→ℝ}(hχ:Continuous χ)(h0:∀x,3 < |x|→χ x=0){α:ℝ}(hα:0<α)(s σ:ℝ){N:ℝ}(hN:0<N)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    Integrable (truncatedAdjointSpectrum χ α s σ N T g) ∧
      MemLp (truncatedAdjointSpectrum χ α s σ N T g) 2 volume:=
  ⟨(truncatedAdjointSpectrum_continuous hχ hα s σ N hT hg hI).integrable_of_hasCompactSupport
      (truncatedAdjointSpectrum_compact h0 α s σ hN T g),
    (truncatedAdjointSpectrum_continuous hχ hα s σ N hT hg hI).memLp_of_hasCompactSupport
      (truncatedAdjointSpectrum_compact h0 α s σ hN T g)⟩

def truncatedAdjoint (χ:ℝ→ℝ)(α s σ N:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(x:ℝ):ℂ:=
  ((N^(s-σ):ℝ):ℂ)*(∫y,actualSmoothTruncatedKernel χ 4 N α s 0 0 0 (-T y) (x-y)*g y)

theorem truncatedAdjoint_inverse {χ:ℝ→ℝ}(hχ:Continuous χ)(h0:∀x,3 < |x|→χ x=0)(α s σ:ℝ){N:ℝ}(hN:0<N)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    truncatedAdjoint χ α s σ N T g=𝓕⁻ (truncatedAdjointSpectrum χ α s σ N T g):=by
  funext x
  let P:=fun z:ℝ×ℝ=>(2*Real.pi*z.2)*x-adjointPhase α T z.1 z.2
  let A:=fun z:ℝ×ℝ=>truncatedAdjointAmplitude χ s N z.2*Complex.exp ((P z:ℝ)*Complex.I)*g z.1
  have hP:Measurable P:=((measurable_const.mul measurable_snd).mul measurable_const).sub (adjointPhase_measurable α hT)
  have hA:Measurable A:=(((truncatedAdjointAmplitude_continuous hχ s N).measurable.comp measurable_snd).mul
    (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hP).mul measurable_const))).mul (hg.comp measurable_fst)
  have hAI:Integrable A ((volume:Measure ℝ).prod volume):=by
    refine (hI.norm.mul_prod (truncatedAdjointAmplitude_integrable hχ h0 s hN).norm).mono' hA.aestronglyMeasurable ?_
    exact ae_of_all _ (fun z=>by unfold A;rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,mul_comm])
  unfold truncatedAdjoint
  simp_rw [truncatedKernel_inverse h0 α s hN]
  have he:(∫y,(∫η,truncatedAdjointAmplitude χ s N η*
        Complex.exp (((2*Real.pi*η)*(x-y)+(-T y)*|2*Real.pi*η|^α:ℝ)*Complex.I))*g y)=∫y,∫η,A (y,η):=by
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by
      dsimp only
      rw [←integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ (fun η=>by
        unfold A P adjointPhase
        dsimp only
        congr 3
        push_cast
        ring))
  rw [he,integral_integral_swap hAI,Real.fourierInv_eq',←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun η=>by
    dsimp only
    rw [truncatedAdjointSpectrum]
    unfold adjointRaw
    have he: (∫y,A (y,η))=truncatedAdjointAmplitude χ s N η*Complex.exp (((2*Real.pi*η)*x:ℝ)*Complex.I)*
        (∫y,Complex.exp ((-adjointPhase α T y η:ℝ)*Complex.I)*g y):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun y=>by
        unfold A P
        dsimp only
        push_cast
        rw [sub_mul,Complex.exp_sub,neg_mul,Complex.exp_neg,div_eq_mul_inv]
        ring)
    rw [he]
    rw [smul_eq_mul,Real.inner_apply]
    have hphase:(2*Real.pi*(η*x))=2*Real.pi*η*x:=by ring
    rw [hphase]
    ring)

def adjointAnnulusSpectrum:=truncatedAdjointSpectrum dyadicCutoff

theorem annulusAdj_inverse (α s σ:ℝ){N:ℝ}(hN:0<N)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    annulusAdj α s σ N T g=𝓕⁻ (adjointAnnulusSpectrum α s σ N T g):=
  truncatedAdjoint_inverse dyadicCutoff_smooth.continuous (fun _=>dyadicCutoff_zero_large) α s σ hN hT hg hI

theorem annulusAdj_square {α:ℝ}(hα:0<α)(s σ:ℝ){N:ℝ}(hN:0<N)
    {T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g):
    (∫⁻x,‖annulusAdj α s σ N T g x‖ₑ^(2:ℝ))=∫⁻η,‖adjointAnnulusSpectrum α s σ N T g η‖ₑ^(2:ℝ):=by
  obtain ⟨h1,h2⟩:=truncatedAdjointSpectrum_mem dyadicCutoff_smooth.continuous (fun _=>dyadicCutoff_zero_large) hα s σ hN hT hg hI
  rw [annulusAdj_inverse α s σ hN hT hg hI]
  exact adjointInverse_square h2 h1

end
end R532.CFJLZ36
