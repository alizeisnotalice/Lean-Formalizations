module
public import R532.ActualAnnularSharpLp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform BigOperators
noncomputable section

theorem lineSmoothOperator_ae {a r:ℝ}(hr:0<r)(f:LineL2):
    (𝓕⁻ ((lineCutoffFrequency_mem a r f).toLp _):LineL2)=ᵐ[volume]lineSmoothOperator a r f:=
  lineInv_toLp _ (lineCutoffFrequency_integrable (a:=a) hr f)

theorem lineSmoothOperator_add {a r:ℝ}(hr:0<r)(f g:LineL2)(x:ℝ):
    lineSmoothOperator a r (f+g) x=lineSmoothOperator a r f x+lineSmoothOperator a r g x:=by
  have hF:(lineCutoffFrequency a r (f+g))=ᵐ[volume](lineCutoffFrequency a r f+lineCutoffFrequency a r g):=by
    have H:𝓕 (f+g)=(𝓕 f+𝓕 g:LineL2):=fourier_add f g
    unfold lineCutoffFrequency
    rw[H]
    filter_upwards [Lp.coeFn_add (𝓕 f:LineL2) (𝓕 g:LineL2)] with y hy
    change lineCutoff a r y*(𝓕 f+𝓕 g:LineL2) y=_
    rw[hy,Pi.add_apply,mul_add]
    rfl
  unfold lineSmoothOperator
  rw[Real.fourierInv_congr_ae hF x]
  simp only[lineFourierInv_function,Pi.add_apply,mul_add]
  rw[integral_add]
  · apply (lineCutoffFrequency_integrable (a:=a) hr f).mono
    · have H:Measurable (fun ξ=>linePhase ξ x):=by unfold linePhase;fun_prop
      exact H.aestronglyMeasurable.mul (lineCutoffFrequency_integrable (a:=a) hr f).aestronglyMeasurable
    · exact ae_of_all _ fun y=>by simp
  · apply (lineCutoffFrequency_integrable (a:=a) hr g).mono
    · have H:Measurable (fun ξ=>linePhase ξ x):=by unfold linePhase;fun_prop
      exact H.aestronglyMeasurable.mul (lineCutoffFrequency_integrable (a:=a) hr g).aestronglyMeasurable
    · exact ae_of_all _ fun y=>by simp

theorem lineSmoothOperator_two_energy {a r:ℝ}(hr:0<r)(f:LineL2):
    (∫⁻x,‖lineSmoothOperator a r f x‖ₑ^(2:ℝ))=
      ∫⁻ξ,‖lineCutoff a r ξ‖ₑ^(2:ℝ)*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ):=by
  let h:LineL2:=(lineCutoffFrequency_mem a r f).toLp _
  have he: (∫⁻x,‖lineSmoothOperator a r f x‖ₑ^(2:ℝ))=(∫⁻x,‖(𝓕⁻ h:LineL2) x‖ₑ^(2:ℝ)):=by
    apply lintegral_congr_ae
    filter_upwards [lineSmoothOperator_ae (a:=a) hr f] with x hx
    rw[hx]
  have Hnorm:‖(𝓕⁻ h:LineL2)‖=‖h‖:=by
    have H:=Lp.norm_fourier_eq (𝓕⁻ h:LineL2)
    rwa[fourier_fourierInv_eq,eq_comm] at H
  rw[he]
  simp only [show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast]
  rw[lintegral_norm_nat_pow ((Lp.memLp (𝓕⁻ h:LineL2)).integrable_norm_pow (by norm_num)),
    ←frequencyL2_norm_sq,Hnorm,frequencyL2_norm_sq,
    ←lintegral_norm_nat_pow ((Lp.memLp h).integrable_norm_pow (by norm_num))]
  apply lintegral_congr_ae
  filter_upwards [(lineCutoffFrequency_mem a r f).coeFn_toLp] with x hx
  change h x=_ at hx
  rw[hx,lineCutoffFrequency,eNorm_mul,mul_pow]

theorem lineSmoothOperator_Linf {a r C:ℝ}(hr:0<r)(hC:0≤C)(f:LineL2)
    (hf:∀ᵐy∂volume,‖f y‖≤C)(x:ℝ):
    ‖lineSmoothOperator a r f x‖≤annularKernelL1.toReal*C:=by
  have he:lineSmoothOperator a r f x=∫y,𝓕⁻ (lineCutoff a r) (x-y)*f y:=
    lineSmooth_convolution _ (lineCutoff_compact hr) (lineCutoff_smooth a r) f x
  let K:=𝓕⁻ (lineCutoff a r)
  have hI:=lineCutoff_inverse_integrable (a:=a) hr
  have hm:MeasurePreserving (fun y:ℝ=>x-y) volume volume:=volume.measurePreserving_sub_left x
  have hk:Integrable (fun y=>K (x-y)):=memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hI).comp_measurePreserving hm)
  have hprod:Integrable (fun y=>K (x-y)*f y):=by
    apply (hk.norm.const_mul C).mono
    · exact hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
    · filter_upwards [hf] with y hy
      rw[norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_comm _ _)
  rw[he]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _≤∫y,‖K (x-y)‖*C:=integral_mono_ae hprod.norm (hk.norm.mul_const C) (by
      filter_upwards[hf] with y hy
      rw[norm_mul];exact mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    _=(∫y,‖K (x-y)‖)*C:=integral_mul_const _ _
    _=annularKernelL1.toReal*C:=by
      rw[hm.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (fun y=>‖K y‖)]
      have H:=lineCutoff_inverse_EL1 (a:=a) hr
      rw[←ofReal_integral_norm_eq_lintegral_eNorm hI] at H
      rw[←H,ENNReal.toReal_ofReal (by positivity)]

end
end R532.CFJLZSelection
