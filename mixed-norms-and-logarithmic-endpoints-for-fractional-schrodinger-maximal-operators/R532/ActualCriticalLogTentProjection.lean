module
public import R532.ActualCriticalLogTentKernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Fourier.Convolution
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform Convolution
noncomputable section
set_option maxHeartbeats 3000000

theorem actualCriticalLogTentKernel_joint:
    Measurable (fun z:ℝ×ℝ=>actualCriticalLogTentKernel z.1 z.2):=by
  unfold actualCriticalLogTentKernel
  simp_rw [lineFourierInv_function]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (ν:=volume) (f:=fun z:((ℝ×ℝ)×ℝ)=>linePhase z.2 z.1.2*(actualCriticalLogTent z.1.1 z.2:ℂ))
  apply Measurable.stronglyMeasurable
  have H:Measurable (fun z:(ℝ×ℝ)×ℝ=>actualCriticalLogTent z.1.1 z.2):=by
    unfold actualCriticalLogTent;fun_prop
  exact (show Measurable (fun z:(ℝ×ℝ)×ℝ=>linePhase z.2 z.1.2) by unfold linePhase;fun_prop).mul
    (Complex.continuous_ofReal.measurable.comp H)

theorem actualCriticalLogTentKernel_measurable (a:ℝ):Measurable (actualCriticalLogTentKernel a):=
  actualCriticalLogTentKernel_joint.comp (measurable_const.prodMk measurable_id)

theorem actualCriticalLogTentKernel_integrable_one:
    Integrable (actualCriticalLogTentKernel 1):=by
  apply (integrable_inv_one_add_sq.const_mul 4).mono' (actualCriticalLogTentKernel_measurable 1).aestronglyMeasurable
  refine ae_of_all _ fun z=>?_
  have H0:0<1+z^2:=by positivity
  by_cases h:z^2≤1
  · refine (actualCriticalLogTentKernel_bound z).trans ?_
    change 2≤4/(1+z^2)
    exact (le_div_iff₀ H0).mpr (by linarith)
  · have hz:z≠0:=by intro he;rw [he,zero_pow (by norm_num)] at h;exact h (by norm_num)
    refine (actualCriticalLogTentKernel_osc hz).trans ?_
    change _≤4/(1+z^2)
    apply div_le_div_of_nonneg_left (by norm_num) H0
    have hπ:1≤(2*Real.pi)^2:=by nlinarith [Real.pi_gt_three]
    have hπ':2≤(2*Real.pi)^2:=by nlinarith [Real.pi_gt_three]
    rw [mul_pow]
    have H:=mul_le_mul_of_nonneg_right hπ' (sq_nonneg z)
    nlinarith

theorem actualCriticalLogTentKernel_integrable {a:ℝ}(ha:0<a):
    Integrable (actualCriticalLogTentKernel a):=by
  have H : actualCriticalLogTentKernel a = fun z => (a:ℂ)*actualCriticalLogTentKernel 1 (a*z) := funext (actualCriticalLogTentKernel_scaling ha)
  rw [H]
  exact (actualCriticalLogTentKernel_integrable_one.comp_mul_left' ha.ne').const_mul _

theorem actualCriticalLogTentKernel_L1 {a:ℝ}(ha:0<a):
    (∫⁻x,‖actualCriticalLogTentKernel a x‖ₑ)=∫⁻x,‖actualCriticalLogTentKernel 1 x‖ₑ:=by
  rw [←ofReal_integral_norm_eq_lintegral_eNorm (actualCriticalLogTentKernel_integrable ha),
    ←ofReal_integral_norm_eq_lintegral_eNorm actualCriticalLogTentKernel_integrable_one]
  congr 1
  simp_rw [actualCriticalLogTentKernel_scaling ha,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x=>‖actualCriticalLogTentKernel 1 x‖) a,abs_of_pos (inv_pos.mpr ha),smul_eq_mul,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]

def actualCriticalLogTentProject (a:ℝ)(g:SchwartzMap ℝ ℂ)(x:ℝ):ℂ:=
  𝓕⁻ (fun ξ=>((actualCriticalLogTent a ξ):ℂ)*(𝓕 g) ξ) x

theorem actualCriticalLogTentProject_joint (g:SchwartzMap ℝ ℂ):
    Measurable (fun z:ℝ×ℝ=>actualCriticalLogTentProject z.1 g z.2):=by
  unfold actualCriticalLogTentProject
  simp_rw [lineFourierInv_function]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (ν:=volume) (f:=fun z:((ℝ×ℝ)×ℝ)=>linePhase z.2 z.1.2*((actualCriticalLogTent z.1.1 z.2:ℂ)*(𝓕 g : SchwartzMap ℝ ℂ) z.2))
  apply Measurable.stronglyMeasurable
  have H:Measurable (fun z:(ℝ×ℝ)×ℝ=>actualCriticalLogTent z.1.1 z.2):=by unfold actualCriticalLogTent;fun_prop
  exact (show Measurable (fun z:(ℝ×ℝ)×ℝ=>linePhase z.2 z.1.2) by unfold linePhase;fun_prop).mul
    ((Complex.continuous_ofReal.measurable.comp H).mul ((𝓕 g).continuous.measurable.comp measurable_snd))

theorem actualCriticalLogTentProject_convolution {a:ℝ}(ha:0<a)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    actualCriticalLogTentProject a g x=∫y,actualCriticalLogTentKernel a (x-y)*g y:=by
  let K:=actualCriticalLogTentKernel a
  let V:ℝ→ℂ:=fun ξ=>(actualCriticalLogTent a ξ:ℂ)
  have hK:Integrable K:=actualCriticalLogTentKernel_integrable ha
  have hV:Integrable V:=actualCriticalLogTent_integrable ha
  have hVC:Continuous V:=Complex.continuous_ofReal.comp (actualCriticalLogTent_measurable ha)
  have hKV : 𝓕 V = fun x => K (-x) := by funext z; unfold K actualCriticalLogTentKernel; rw [Real.fourierInv_eq_fourier_neg,neg_neg]
  have hVF : Integrable (𝓕 V) := by rw [hKV]; exact hK.comp_neg
  have hF:𝓕 K=V:=hVC.fourier_fourierInv_eq hV hVF
  let F:ℝ→ℂ:=(g:ℝ→ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] K
  have hFI:Integrable F:=g.integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hK
  have hFC:Continuous F:= (show BddAbove (range fun x=>‖g x‖) from
      ⟨SchwartzMap.seminorm ℝ 0 0 g,fun y ⟨x,hx⟩=>hx ▸ g.norm_le_seminorm ℝ x⟩).continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℂ ℂ) g.continuous hK
  have hFF:𝓕 F=(fun ξ=>V ξ*(𝓕 g) ξ):=by
    funext ξ
    unfold F
    rw [Real.fourier_mul_convolution_eq g.integrable hK,hF,SchwartzMap.fourier_coe]
    ring
  have hF' : Integrable (𝓕 F):=by
    rw [hFF]
    apply ((show Integrable (fun ξ:ℝ=>(𝓕 g : SchwartzMap ℝ ℂ) ξ) volume from (𝓕 g : SchwartzMap ℝ ℂ).integrable).norm).mono' (hVC.aestronglyMeasurable.mul (𝓕 g).continuous.aestronglyMeasurable)
    exact ae_of_all _ fun ξ=>by
      change ‖V ξ*(𝓕 g) ξ‖ ≤ ‖(𝓕 g) ξ‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Complex.norm_real,Real.norm_of_nonneg (actualCriticalLogTent_nonneg _ _)];exact actualCriticalLogTent_le_one ha ξ)
  have HH:=hFC.fourierInv_fourier_eq hFI hF'
  rw [hFF] at HH
  change actualCriticalLogTentProject a g=F at HH
  rw [HH]
  unfold F convolution
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by simp [ContinuousLinearMap.mul_apply',mul_comm,K]

theorem actualCriticalLogTentProject_power {a p:ℝ}(ha:0<a)(hp:1<p)(g:SchwartzMap ℝ ℂ):
    (∫⁻x,‖actualCriticalLogTentProject a g x‖ₑ^p)≤
      (∫⁻x,‖actualCriticalLogTentKernel 1 x‖ₑ)^p*(∫⁻x,‖g x‖ₑ^p):=by
  simp_rw [actualCriticalLogTentProject_convolution ha g]
  have H:=lineConvolution_young (actualCriticalLogTentKernel a) g (actualCriticalLogTentKernel_measurable a) g.continuous.measurable hp
  rwa [actualCriticalLogTentKernel_L1 ha] at H

end
end R532
