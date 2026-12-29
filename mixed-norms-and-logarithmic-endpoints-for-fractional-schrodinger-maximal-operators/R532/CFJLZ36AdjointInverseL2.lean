module
public import R532.CFJLZ36AdjointCutoff
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
namespace R532.CFJLZ36
open Set MeasureTheory Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap TemperedDistribution ContDiff InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

/-- Generic actual Fourier inverse pairing. Proof adapted from the
already verified L¹/L² compatibility in ActualAnnularFourierL1L2,
using the existing physical GlideSchwartz instead of importing the
unrelated 69-module broad-incidence closure. -/
theorem adjointInverse_pair (f:ℝ→ℂ)(hf:Integrable f)(v:GlideSchwartz):
    (∫x,v x*(𝓕⁻ f) x)=∫η,(𝓕⁻ v) η*f η:=by
  have H:=VectorFourier.integral_fourierIntegral_smul_eq_flip (μ:=volume) (ν:=volume)
    (L:= -innerₗ ℝ) (f:=f) (g:=(v:ℝ→ℂ)) Real.continuous_fourierChar
      (by fun_prop :Continuous (fun p:ℝ×ℝ=>(-innerₗ ℝ) p.1 p.2)) hf v.integrable
  have hflip:(-innerₗ ℝ).flip = -innerₗ ℝ:=by
    ext x y
    simp [real_inner_comm]
  rw [hflip] at H
  have hEq(g:ℝ→ℂ)(x:ℝ):VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) g x=(𝓕⁻ g) x:=by
    rw [Real.fourierInv_eq]
    simp [VectorFourier.fourierIntegral]
  simp_rw [hEq,smul_eq_mul] at H
  rw [SchwartzMap.fourierInv_coe] at H
  simpa only [mul_comm] using H

theorem adjointInverse_L1L2 (h:GlideL2)(hI:Integrable (h:ℝ→ℂ)):
    (𝓕⁻ h:GlideL2)=ᵐ[volume] 𝓕⁻ (h:ℝ→ℂ):=by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕⁻ h)).locallyIntegrable (by norm_num)
  · have he:𝓕⁻ (h:ℝ→ℂ)=(Real.Lp.fourierTransformInv ((memLp_one_iff_integrable.mpr hI).toLp):ℝ→ℂ):=
        (Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hI)).symm
    rw [he]
    exact (BoundedContinuousFunction.continuous _).locallyIntegrable
  intro g hg hc
  let G:GlideSchwartz:=(hc.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have H:=Lp.fourierInv_toTemperedDistribution_eq h
  have H':(∫x,(𝓕⁻ G) x*h x)=(∫x,G x*(𝓕⁻ h:GlideL2) x):=by
    have hH:=congrArg (fun F:TemperedDistribution ℝ ℂ=>F G) H
    simpa only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] using hH
  rw [←adjointInverse_pair _ hI G] at H'
  simpa [G,Complex.real_smul] using H'.symm

theorem adjointInverse_toLp {f:ℝ→ℂ}(hf:MemLp f 2)(hfI:Integrable f):
    (𝓕⁻ (hf.toLp f):GlideL2)=ᵐ[volume] 𝓕⁻ f:=by
  have hI:Integrable (hf.toLp f:GlideL2):=hfI.congr hf.coeFn_toLp.symm
  filter_upwards [adjointInverse_L1L2 _ hI] with x hx
  exact hx.trans (Real.fourierInv_congr_ae hf.coeFn_toLp x)

theorem adjointInverse_square {f:ℝ→ℂ}(hf:MemLp f 2)(hfI:Integrable f):
    (∫⁻x,‖(𝓕⁻ f) x‖ₑ^(2:ℝ))=∫⁻η,‖f η‖ₑ^(2:ℝ):=by
  let F:=hf.toLp f
  let V:GlideL2:=𝓕⁻ F
  have hv:(V:ℝ→ℂ)=ᵐ[volume] 𝓕⁻ f:=adjointInverse_toLp hf hfI
  have hVF:‖V‖=‖F‖:=(Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map F
  have hV:=Lp.memLp V
  have hF:=Lp.memLp F
  rw [Lp.norm_def,Lp.norm_def] at hVF
  have H: eLpNorm (V:ℝ→ℂ) 2 volume=eLpNorm (F:ℝ→ℂ) 2 volume:=
    (ENNReal.toReal_eq_toReal_iff' hV.eLpNorm_lt_top.ne hF.eLpNorm_lt_top.ne).mp hVF
  rw [eLpNorm_congr_ae hv,eLpNorm_congr_ae hf.coeFn_toLp] at H
  have hMv:MemLp (𝓕⁻ f) 2 volume:=(memLp_congr_ae hv).mp hV
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hMv.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,ENNReal.toReal_ofNat] at H
  have H':=congrArg (fun t:ℝ≥0∞=>t^(2:ℝ)) H
  simp only [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at H'
  exact H'

end
end R532.CFJLZ36
