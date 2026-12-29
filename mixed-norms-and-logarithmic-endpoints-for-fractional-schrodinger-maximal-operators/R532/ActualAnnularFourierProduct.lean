module
public import R532.ActualAnnularFourierL1L2
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform Convolution ComplexConjugate
noncomputable section

def lineConvolution (f g:ℝ→ℂ):ℝ→ℂ:=f ⋆[ContinuousLinearMap.mul ℂ ℂ] g

theorem lineConvolution_apply (f g:ℝ→ℂ)(x:ℝ):
    lineConvolution f g x=∫y,f y*g (x-y):=by
  simp [lineConvolution,MeasureTheory.convolution_def]

theorem lineConvolution_integrable {f g:ℝ→ℂ}(hf:Integrable f)(hg:Integrable g):
    Integrable (lineConvolution f g):=hf.integrable_convolution _ hg

theorem lineConvolution_bound {f g:ℝ→ℂ}(hf:MemLp f 2)(hg:MemLp g 2)(x:ℝ):
    ‖lineConvolution f g x‖≤(∫y,‖f y‖^2)^(1/2:ℝ)*(∫y,‖g y‖^2)^(1/2:ℝ):=by
  rw[lineConvolution_apply]
  have hmp:MeasurePreserving (fun y:ℝ=>x-y) volume volume:=volume.measurePreserving_sub_left x
  have H:=integral_mul_norm_le_Lp_mul_Lq (p:=2) (q:=2) (by norm_num [Real.holderConjugate_iff])
    (show MemLp f (ENNReal.ofReal 2) by simpa using hf)
    (show MemLp (fun y=>g (x-y)) (ENNReal.ofReal 2) by simpa [Function.comp_def] using hg.comp_measurePreserving hmp)
  simp only [Real.rpow_two] at H
  have he:(∫y,‖g (x-y)‖^2)=(∫y,‖g y‖^2):=
    hmp.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (fun y=>‖g y‖^2)
  rw[he] at H
  exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_mul] using H)

theorem lineConvolution_memLp {f g:ℝ→ℂ}(hf:MemLp f 2)(hg:MemLp g 2)
    (hf1:Integrable f)(hg1:Integrable g):MemLp (lineConvolution f g) 2:=by
  have hI:=lineConvolution_integrable hf1 hg1
  rw[memLp_two_iff_integrable_sq_norm hI.aestronglyMeasurable]
  apply (hI.norm.const_mul ((∫y,‖f y‖^2)^(1/2:ℝ)*(∫y,‖g y‖^2)^(1/2:ℝ))).mono
  · exact (hI.aestronglyMeasurable.norm.pow 2)
  · exact ae_of_all _ fun x=>by
      have hB:=lineConvolution_bound hf hg x
      have hn:0≤(∫y,‖f y‖^2)^(1/2:ℝ)*(∫y,‖g y‖^2)^(1/2:ℝ):=by positivity
      rw[Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hB (norm_nonneg (lineConvolution f g x))]

theorem lineConvolution_fourierInv {f g:ℝ→ℂ}(hf:Integrable f)(hg:Integrable g)(x:ℝ):
    𝓕⁻ (lineConvolution f g) x=(𝓕⁻ f x)*(𝓕⁻ g x):=by
  simp only [Real.fourierInv_eq_fourier_neg,lineConvolution]
  exact Real.fourier_mul_convolution_eq hf hg (-x)

theorem lineConvolution_positive {f g:ℝ→ℂ}(hf:∀ᵐ x∂volume,x>0∨f x=0)
    (hg:∀ᵐ x∂volume,x>0∨g x=0){x:ℝ}(hx:x≤0):lineConvolution f g x=0:=by
  rw[lineConvolution_apply]
  have hp:MeasurePreserving (fun y:ℝ=>x-y) volume volume:=volume.measurePreserving_sub_left x
  apply integral_eq_zero_of_ae
  filter_upwards [hf,hp.quasiMeasurePreserving.ae hg] with y hy hz
  rcases hy with hy|hy
  · rcases hz with hz|hz
    · exfalso;linarith
    · simp[hz]
  · simp[hy]

theorem lineConvolution_negative {f g:ℝ→ℂ}(hf:∀ᵐ x∂volume,x≤0∨f x=0)
    (hg:∀ᵐ x∂volume,x≤0∨g x=0){x:ℝ}(hx:0<x):lineConvolution f g x=0:=by
  rw[lineConvolution_apply]
  have hp:MeasurePreserving (fun y:ℝ=>x-y) volume volume:=volume.measurePreserving_sub_left x
  apply integral_eq_zero_of_ae
  filter_upwards [hf,hp.quasiMeasurePreserving.ae hg] with y hy hz
  rcases hy with hy|hy
  · rcases hz with hz|hz
    · exfalso;linarith
    · simp[hz]
  · simp[hy]

end
end R532.CFJLZSelection
