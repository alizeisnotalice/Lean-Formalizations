module
public import R532.ActualOtherEdgeFourier
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000

theorem otherEdgeKernel_fourier (α N t x:ℝ)(hN:0<N):
    otherEdgeKernel α N t x=
      ∫η,otherEdgeWide (2*Real.pi*η/N)*Complex.exp ((2*Real.pi*η*x+t*|2*Real.pi*η|^α:ℝ)*Complex.I):=by
  let F:=actualFractionalIntegrand α otherEdgeWideRoot (N*x) (N^α*t)
  let a:=2*Real.pi/N
  have ha:0<a:=div_pos Real.two_pi_pos hN
  have hEq:∀η,F (a*η)=otherEdgeWide (2*Real.pi*η/N)*Complex.exp ((2*Real.pi*η*x+t*|2*Real.pi*η|^α:ℝ)*Complex.I):=by
    intro η
    unfold F actualFractionalIntegrand otherEdgeWide actualPhaseExp
    have H:N*(a*η)=2*Real.pi*η:=by unfold a;field_simp <;> ring
    rw[show a*η=2*Real.pi*η/N by unfold a;ring]
    congr 2
    have hPow:N^α*|(2*Real.pi*η/N)|^α=|2*Real.pi*η|^α:=by
      rw[abs_div,abs_of_pos hN,Real.div_rpow (abs_nonneg _) hN.le]
      field_simp [(Real.rpow_pos_of_pos hN α).ne']
    have hPhase:(N*x)*(2*Real.pi*η/N)+(N^α*t)*|2*Real.pi*η/N|^α=2*Real.pi*η*x+t*|2*Real.pi*η|^α:=by
      rw[show (N^α*t)*|2*Real.pi*η/N|^α=t*(N^α*|2*Real.pi*η/N|^α) by ring,hPow]
      field_simp
    exact congrArg (fun r:ℝ=>((r:ℂ)*Complex.I)) hPhase
  simp_rw[←hEq]
  rw[Measure.integral_comp_mul_left F a,abs_of_pos (inv_pos.mpr ha),Complex.real_smul]
  unfold otherEdgeKernel
  change ((N/(2*Real.pi):ℝ):ℂ)*∫ξ,F ξ=((a⁻¹:ℝ):ℂ)*∫ξ,F ξ
  rw[show a⁻¹=N/(2*Real.pi) by unfold a;rw[inv_div] ]

theorem otherEdgeAdj_fourier (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(hT:Measurable T)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g)(x:ℝ):
    otherEdgeAdj α N T g x=(𝓕⁻ (otherEdgeFreq α N T g)) x:=by
  let χ:=fun η:ℝ=>otherEdgeWide (2*Real.pi*η/N)
  let H:=fun y η:ℝ=>χ η*Complex.exp ((2*Real.pi*η*(x-y)-T y*|2*Real.pi*η|^α:ℝ)*Complex.I)*g y
  have hχ:Continuous χ:=otherEdgeWide_smooth.continuous.comp ((continuous_const.mul continuous_id).div_const _)
  have hχS:HasCompactSupport χ:=otherEdgeWide_scaled_compact hN
  have hχI:Integrable χ:=hχ.integrable_of_hasCompactSupport hχS
  have hH:Integrable (fun z:ℝ×ℝ=>H z.1 z.2) ((volume:Measure ℝ).prod volume):=by
    apply (hI.mul_prod hχI).mono
    · have hE:Measurable (fun z:ℝ×ℝ=>Complex.exp ((2*Real.pi*z.2*(x-z.1)-T z.1*|2*Real.pi*z.2|^α:ℝ)*Complex.I)):=by fun_prop
      exact (((hχ.measurable.comp measurable_snd).mul hE).mul (hg.comp measurable_fst)).aestronglyMeasurable
    · exact ae_of_all _ fun z=>by dsimp[H];rw[norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,mul_comm]
  calc
    _=∫y,∫η,H y η:=by
      unfold otherEdgeAdj
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        dsimp only
        rw[otherEdgeKernel_fourier _ _ _ _ hN,←integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ fun η=>by
          dsimp[H,χ]
          congr 3
          push_cast;ring
    _=∫η,∫y,H y η:=integral_integral_swap hH
    _=_:=by
      rw[lineFourierInv_function]
      apply integral_congr_ae
      exact ae_of_all _ fun η=>by
        dsimp only
        unfold otherEdgeFreq otherEdgeRaw
        rw[←integral_const_mul,←integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y=>by
          unfold H χ linePhase
          dsimp only
          rw[show ((2*Real.pi*η*(x-y)-T y*|2*Real.pi*η|^α:ℝ):ℂ)*Complex.I=
            ((2*Real.pi*η*x:ℝ):ℂ)*Complex.I+((-(2*Real.pi*η*y+T y*|2*Real.pi*η|^α):ℝ):ℂ)*Complex.I by push_cast;ring,
            Complex.exp_add]
          ring

theorem otherEdgeAdj_measurable (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(hT:Measurable T)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g):
    Measurable (otherEdgeAdj α N T g):=by
  have H:(otherEdgeAdj α N T g)=𝓕⁻ (otherEdgeFreq α N T g):=funext (otherEdgeAdj_fourier α N hN T hT g hg hI)
  rw[H,←Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr (otherEdgeFreq_integrable hN α T hT g hg hI).1)]
  exact (BoundedContinuousFunction.continuous _).measurable

theorem otherEdgeAdj_two (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(hT:Measurable T)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g):
    Integrable (fun x=>‖otherEdgeAdj α N T g x‖^2)∧
      (∫⁻x,‖otherEdgeAdj α N T g x‖ₑ^(2:ℝ))=∫⁻η,‖otherEdgeFreq α N T g η‖ₑ^(2:ℝ):=by
  obtain ⟨hF,hFL⟩:=otherEdgeFreq_integrable hN α T hT g hg hI
  let f:LineL2:=hFL.toLp _
  have hAE:(𝓕⁻ f:LineL2)=ᵐ[volume]otherEdgeAdj α N T g:=by
    have H:=lineInv_toLp hFL hF
    filter_upwards[H] with x hx
    exact hx.trans (otherEdgeAdj_fourier α N hN T hT g hg hI x).symm
  have hMem0:MemLp ((𝓕⁻ f:LineL2):ℝ→ℂ) 2:=Lp.memLp _
  have hMem:MemLp (otherEdgeAdj α N T g) 2:=MemLp.congr_norm hMem0 (hMem0.aestronglyMeasurable.congr hAE) (hAE.mono fun x hx=>congrArg norm hx)
  refine ⟨by simpa using hMem.integrable_norm_pow (by norm_num:2≠0),?_⟩
  have he:(∫⁻x,‖otherEdgeAdj α N T g x‖ₑ^(2:ℝ))=∫⁻x,‖(𝓕⁻ f:LineL2) x‖ₑ^(2:ℝ):=by
    apply lintegral_congr_ae
    filter_upwards[hAE] with x hx
    rw[hx]
  rw[he,←lineFourier_two_energy (𝓕⁻ f:LineL2),fourier_fourierInv_eq]
  apply lintegral_congr_ae
  filter_upwards[hFL.coeFn_toLp] with x hx
  change f x=_ at hx
  rw[hx]
end
end R532
