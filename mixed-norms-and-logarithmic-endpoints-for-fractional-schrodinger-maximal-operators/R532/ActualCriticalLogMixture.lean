module
public import R532.ActualCriticalLogOperator
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def actualCriticalLogMixWeight (γ a:ℝ):ℝ:=a*deriv (deriv (actualCriticalLogSymbol γ)) a

def actualCriticalLogMixIntegrand (γ a z:ℝ):ℂ:=
  (actualCriticalLogMixWeight γ a:ℂ)*actualCriticalLogTentKernel (a/(2*Real.pi)) z

def actualCriticalLogMixKernel (γ z:ℝ):ℂ:=
  ∫a in Ioi (0:ℝ),actualCriticalLogMixIntegrand γ a z

theorem actualCriticalLogMixWeight_measurable (γ:ℝ):Measurable (actualCriticalLogMixWeight γ):=by
  unfold actualCriticalLogMixWeight
  have hD:ContDiff ℝ ∞ (deriv (deriv (actualCriticalLogSymbol γ))):=by
    simpa only [Function.iterate_succ,Function.iterate_zero,Function.iterate_one,Function.comp_apply,id_eq] using ContDiff.iterate_deriv 2 (actualCriticalLogSymbol_smooth γ)
  exact (continuous_id.mul hD.continuous).measurable

theorem actualCriticalLogMixIntegrand_measurable (γ:ℝ):
    Measurable (fun z:ℝ×ℝ=>actualCriticalLogMixIntegrand γ z.1 z.2):=by
  exact (Complex.continuous_ofReal.measurable.comp ((actualCriticalLogMixWeight_measurable γ).comp measurable_fst)).mul
    (actualCriticalLogTentKernel_joint.comp ((measurable_fst.div_const _).prodMk measurable_snd))

theorem actualCriticalLogMixKernel_measurable (γ:ℝ):Measurable (actualCriticalLogMixKernel γ):=by
  unfold actualCriticalLogMixKernel
  exact ((actualCriticalLogMixIntegrand_measurable γ).comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable

theorem actualCriticalLogMixIntegrand_lintegral {γ:ℝ}(hγ:0<γ):
    (∫⁻a in Ioi (0:ℝ),∫⁻z,‖actualCriticalLogMixIntegrand γ a z‖ₑ)=
      (∫⁻a in Ioi (0:ℝ),‖actualCriticalLogMixWeight γ a‖ₑ)*(∫⁻z,‖actualCriticalLogTentKernel 1 z‖ₑ):=by
  have hWM:Measurable (fun a=>‖actualCriticalLogMixWeight γ a‖ₑ):=(actualCriticalLogMixWeight_measurable γ).eNorm
  rw [←lintegral_mul_const _ hWM]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  change (∫⁻z,‖actualCriticalLogMixIntegrand γ a z‖ₑ)=_
  have hM:Measurable (fun z=>‖actualCriticalLogTentKernel (a/(2*Real.pi)) z‖ₑ):=(actualCriticalLogTentKernel_measurable _).eNorm
  simp_rw [actualCriticalLogMixIntegrand,eNorm_mul]
  have he:‖(actualCriticalLogMixWeight γ a:ℂ)‖ₑ=‖actualCriticalLogMixWeight γ a‖ₑ:=by rw [←ofReal_norm,Complex.norm_real,ofReal_norm]
  rw [he,lintegral_const_mul _ hM,actualCriticalLogTentKernel_L1 (div_pos ha Real.two_pi_pos)]

theorem actualCriticalLogMixIntegrand_integrable {γ:ℝ}(hγ:0<γ):
    Integrable (fun z:ℝ×ℝ=>actualCriticalLogMixIntegrand γ z.1 z.2)
      ((volume.restrict (Ioi (0:ℝ))).prod volume):=by
  have hM:=actualCriticalLogMixIntegrand_measurable γ
  refine ⟨hM.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm,lintegral_prod _ hM.eNorm.aemeasurable,actualCriticalLogMixIntegrand_lintegral hγ]
  exact ENNReal.mul_lt_top (actualCriticalLog_weight_integrable hγ).hasFiniteIntegral
    actualCriticalLogTentKernel_integrable_one.hasFiniteIntegral

theorem actualCriticalLogMixKernel_integrable {γ:ℝ}(hγ:0<γ):Integrable (actualCriticalLogMixKernel γ):=by
  have hM:=actualCriticalLogMixIntegrand_measurable γ
  refine ⟨(actualCriticalLogMixKernel_measurable γ).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    _≤∫⁻z,∫⁻a in Ioi (0:ℝ),‖actualCriticalLogMixIntegrand γ a z‖ₑ:=lintegral_mono (fun z=>eNorm_integral_le_lintegral_eNorm _)
    _=∫⁻a in Ioi (0:ℝ),∫⁻z,‖actualCriticalLogMixIntegrand γ a z‖ₑ:=lintegral_lintegral_swap (hM.eNorm.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
    _<⊤:=by
      rw [actualCriticalLogMixIntegrand_lintegral hγ]
      exact ENNReal.mul_lt_top (actualCriticalLog_weight_integrable hγ).hasFiniteIntegral actualCriticalLogTentKernel_integrable_one.hasFiniteIntegral

theorem actualCriticalLogMixKernel_convolution {γ:ℝ}(hγ:0<γ)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    actualCriticalLogWeighted γ g x=∫y,actualCriticalLogMixKernel γ (x-y)*g y:=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  let F:=fun z:ℝ×ℝ=>actualCriticalLogMixIntegrand γ z.1 (x-z.2)*g z.2
  have hF:Measurable F:=((actualCriticalLogMixIntegrand_measurable γ).comp
    (measurable_fst.prodMk (measurable_const.sub measurable_snd))).mul (g.continuous.measurable.comp measurable_snd)
  have hFI:Integrable F (μ.prod volume):=by
    have hK:=actualCriticalLogMixIntegrand_integrable hγ
    have hK':Integrable (fun z:ℝ×ℝ=>actualCriticalLogMixIntegrand γ z.1 (x-z.2)) (μ.prod volume):=
      ((MeasurePreserving.id μ).prod ((volume:Measure ℝ).measurePreserving_sub_left x)).integrable_comp_of_integrable hK
    refine (hK'.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 g)).mono' hF.aestronglyMeasurable ?_
    exact ae_of_all _ fun z=>by
      unfold F
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (g.norm_le_seminorm ℝ z.2) (norm_nonneg _)).trans_eq (mul_comm _ _)
  rw [actualCriticalLogWeighted_tent_operator hγ]
  calc
    _=∫a, (∫y,F (a,y))∂μ:=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      change (actualCriticalLogMixWeight γ a:ℂ)*actualCriticalLogTentProject (a/(2*Real.pi)) g x=∫y,F (a,y)
      rw [actualCriticalLogTentProject_convolution (div_pos ha Real.two_pi_pos) g,←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by unfold F actualCriticalLogMixIntegrand;dsimp only;ring
    _=∫y,∫a,F (a,y)∂μ:=integral_integral_swap hFI
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        change (∫a,actualCriticalLogMixIntegrand γ a (x-y)*g y ∂μ)=_
        rw [integral_mul_const]
        rfl

end
end R532
