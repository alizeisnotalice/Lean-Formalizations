module
public import R532.ActualCriticalLogTentProjection
public import R532.Gliding.Weights
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def actualCriticalLogWeighted (γ:ℝ)(g:SchwartzMap ℝ ℂ):SchwartzMap ℝ ℂ:=
  SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol 0 (-γ) 0 0) g

theorem actualCriticalLogWeighted_fourier (γ:ℝ)(g:SchwartzMap ℝ ℂ)(ξ:ℝ):
    (𝓕 (actualCriticalLogWeighted γ g)) ξ=((actualCriticalLogSymbol γ (2*Real.pi*ξ)):ℂ)*(𝓕 g) ξ:=by
  unfold actualCriticalLogWeighted
  rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul]
  unfold glidePaperSymbol actualCriticalLogSymbol actualLogWeight
  simp

theorem actualCriticalLogWeighted_angular_fourier (γ:ℝ)(g:SchwartzMap ℝ ℂ)(ξ:ℝ):
    actualEndpointFourier (actualCriticalLogWeighted γ g) ξ=(actualCriticalLogSymbol γ ξ:ℂ)*actualEndpointFourier g ξ:=by
  unfold actualEndpointFourier
  rw [actualCriticalLogWeighted_fourier,show 2*Real.pi*(ξ/(2*Real.pi))=ξ by field_simp [Real.pi_ne_zero]]

theorem actualCriticalLogWeighted_maximal (α s γ:ℝ)(g:SchwartzMap ℝ ℂ):
    actualEndpointMaximal α s 0 0 0 (actualCriticalLogWeighted γ g)=actualEndpointMaximal α s γ 0 0 g:=by
  funext x
  unfold actualEndpointMaximal
  congr 1
  funext t
  congr 1
  unfold actualEndpointMultiplier
  congr 1
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    dsimp only
    rw [actualCriticalLogWeighted_angular_fourier]
    unfold actualFractionalPhysicalRayIntegrand actualCriticalLogSymbol actualLogWeight
    simp only [Real.rpow_zero,mul_one,div_one,one_mul]
    rw [Real.rpow_neg (actualLogLevel_pos 1 ξ).le,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
    ring

theorem actualCriticalLogWeighted_tent_operator {γ:ℝ}(hγ:0<γ)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    actualCriticalLogWeighted γ g x=
      ∫a in Ioi (0:ℝ),((a*deriv (deriv (actualCriticalLogSymbol γ)) a:ℝ):ℂ)*actualCriticalLogTentProject (a/(2*Real.pi)) g x:=by
  let w:ℝ→ℝ:=fun a=>a*deriv (deriv (actualCriticalLogSymbol γ)) a
  let μ:=volume.restrict (Ioi (0:ℝ))
  have hwI:Integrable w μ:=actualCriticalLog_weight_integrable hγ
  have hwM:Measurable w:=by
    unfold w
    have hD:ContDiff ℝ ∞ (deriv (deriv (actualCriticalLogSymbol γ))):=by simpa only [Function.iterate_succ,Function.iterate_zero,Function.iterate_one,Function.comp_apply,id_eq] using ContDiff.iterate_deriv 2 (actualCriticalLogSymbol_smooth γ)
    exact (continuous_id.mul hD.continuous).measurable
  let ψ:=fun a ξ:ℝ=>(actualCriticalLogTent (a/(2*Real.pi)) ξ:ℂ)
  let U:=fun ξ:ℝ=>linePhase ξ x*(𝓕 g) ξ
  have hψ:Measurable (fun z:ℝ×ℝ=>ψ z.1 z.2):=by
    unfold ψ actualCriticalLogTent;fun_prop
  have hU:Measurable U:=(by unfold U linePhase;fun_prop)
  have hUI:Integrable U:=by
    apply (show Integrable (fun ξ:ℝ=>(𝓕 g : SchwartzMap ℝ ℂ) ξ) volume from (𝓕 g : SchwartzMap ℝ ℂ).integrable).norm.mono' hU.aestronglyMeasurable
    exact ae_of_all _ fun ξ=>by unfold U;rw [norm_mul,linePhase_norm,one_mul]
  let F:=fun z:ℝ×ℝ=>(w z.1:ℂ)*ψ z.1 z.2*U z.2
  have hFI:Integrable F (μ.prod volume):=by
    apply (hwI.norm.mul_prod hUI.norm).mono'
      (((Complex.continuous_ofReal.measurable.comp (hwM.comp measurable_fst)).mul hψ).mul (hU.comp measurable_snd)).aestronglyMeasurable
    have hwAE : ∀ᵐ a∂μ, 0<a := ae_restrict_mem measurableSet_Ioi
    have hAE:∀ᵐ z∂μ.prod volume,0<z.1:=(show QuasiMeasurePreserving (Prod.fst : ℝ×ℝ→ℝ) (μ.prod volume) μ from Measure.quasiMeasurePreserving_fst).tendsto_ae.eventually hwAE
    filter_upwards [hAE] with z hz
    change ‖(w z.1:ℂ)*ψ z.1 z.2*U z.2‖≤‖w z.1‖*‖U z.2‖
    rw [norm_mul,norm_mul,Complex.norm_real]
    have hψB:‖ψ z.1 z.2‖≤1:=by
      unfold ψ
      rw [Complex.norm_real,Real.norm_of_nonneg (actualCriticalLogTent_nonneg _ _)]
      exact actualCriticalLogTent_le_one (div_pos hz Real.two_pi_pos) _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hψB) (norm_nonneg _)
  have hψEq {a:ℝ}(ha:0<a)(ξ:ℝ):ψ a ξ=(actualCriticalLogTent a (2*Real.pi*ξ):ℂ):=by
    unfold ψ actualCriticalLogTent
    rw [abs_mul,abs_of_pos Real.two_pi_pos]
    congr 2
    field_simp [ha.ne',Real.pi_ne_zero] <;> ring
  have hIn(ξ:ℝ):(∫a in Ioi (0:ℝ),(w a:ℂ)*ψ a ξ)=(actualCriticalLogSymbol γ (2*Real.pi*ξ):ℂ):=by
    have hEq:(fun a=>(w a:ℂ)*ψ a ξ)=ᵐ[μ](fun a=>((w a*actualCriticalLogTent a (2*Real.pi*ξ):ℝ):ℂ)):=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      change (w a:ℂ)*ψ a ξ = ((w a*actualCriticalLogTent a (2*Real.pi*ξ):ℝ):ℂ)
      rw [hψEq ha]
      exact (Complex.ofReal_mul _ _).symm
    rw [integral_congr_ae hEq]
    calc
      _ = ((∫a, w a*actualCriticalLogTent a (2*Real.pi*ξ)∂μ:ℝ):ℂ) := integral_ofReal
      _ = _ := by
        congr 1
        exact actualCriticalLog_tent_representation hγ (2*Real.pi*ξ)
  have hOut:actualCriticalLogWeighted γ g x=∫ξ,(actualCriticalLogSymbol γ (2*Real.pi*ξ):ℂ)*U ξ:=by
    have hI : (𝓕⁻ (𝓕 (actualCriticalLogWeighted γ g) : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) = actualCriticalLogWeighted γ g := fourierInv_fourier_eq _
    have H:=congrArg (fun f:SchwartzMap ℝ ℂ=>f x) hI
    rw [lineFourierInv_integral] at H
    rw [←H]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by
      change linePhase ξ x*(𝓕 (actualCriticalLogWeighted γ g):SchwartzMap ℝ ℂ) ξ=(actualCriticalLogSymbol γ (2*Real.pi*ξ):ℂ)*U ξ
      rw [actualCriticalLogWeighted_fourier]
      unfold U;ring
  rw [hOut]
  have hSwap:(∫ξ,(∫a in Ioi (0:ℝ), (w a:ℂ)*ψ a ξ*U ξ))=
      ∫a in Ioi (0:ℝ),∫ξ,(w a:ℂ)*ψ a ξ*U ξ:=(integral_integral_swap hFI).symm
  calc
    _=∫ξ,∫a in Ioi (0:ℝ), (w a:ℂ)*ψ a ξ*U ξ:=by
      apply integral_congr_ae
      exact ae_of_all _ fun ξ=>by
        change (actualCriticalLogSymbol γ (2*Real.pi*ξ):ℂ)*U ξ=∫a in Ioi (0:ℝ),(w a:ℂ)*ψ a ξ*U ξ
        rw [integral_mul_const,hIn]
    _=_:=hSwap
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun a=>by
        change (∫ξ:ℝ,(w a:ℂ)*ψ a ξ*U ξ)=(w a:ℂ)*actualCriticalLogTentProject (a/(2*Real.pi)) g x
        rw [actualCriticalLogTentProject,lineFourierInv_function,←integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun ξ=>by unfold U ψ w;ring

end
end R532
