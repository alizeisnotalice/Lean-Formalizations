module
public import R532.ActualCFJLZLocalOscFourier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap TemperedDistribution ContDiff
noncomputable section

theorem lineFourierInv_function (f:ℝ→ℂ)(x:ℝ):
    (𝓕⁻ f) x=∫s,linePhase s x*f s:=by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [linePhase,Real.inner_apply,smul_eq_mul]
  congr 2
  push_cast
  ring

theorem lineFourierInv_pair (f:ℝ→ℂ)(hf:Integrable f)(g:LinePacket):
    (∫x,g x*(𝓕⁻ f) x)=∫s,(𝓕⁻ g) s*f s:=by
  have hprod:Integrable (fun z:ℝ×ℝ=>g z.1*f z.2)
      ((volume:Measure ℝ).prod volume):=g.integrable.mul_prod hf
  have hp:Integrable (fun z:ℝ×ℝ=>g z.1*(linePhase z.2 z.1*f z.2))
      ((volume:Measure ℝ).prod volume):=by
    apply hprod.mono (by
      have hm:Measurable (fun z:ℝ×ℝ=>linePhase z.2 z.1):=by unfold linePhase;fun_prop
      exact (g.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
        (hm.aestronglyMeasurable.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)))
    exact ae_of_all _ fun z=>by simp [norm_mul]
  simp_rw [lineFourierInv_function, lineFourierInv_integral, ←integral_const_mul, ←integral_mul_const]
  calc
    _ = ∫s,∫x,g x*(linePhase s x*f s):=integral_integral_swap hp
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun s=>by
        apply integral_congr_ae
        exact ae_of_all _ fun x=>by
          dsimp only
          unfold linePhase
          rw[show 2*Real.pi*s*x=2*Real.pi*x*s by ring]
          ring

theorem lineFourierInv_L1L2 (h:Lp ℂ 2 (volume:Measure ℝ))(hI:Integrable h):
    (𝓕⁻ h : Lp ℂ 2 (volume:Measure ℝ)) =ᵐ[volume] 𝓕⁻ (h:ℝ→ℂ):=by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕⁻ h)).locallyIntegrable (by norm_num)
  · have he:𝓕⁻ (h:ℝ→ℂ)=(Real.Lp.fourierTransformInv ((memLp_one_iff_integrable.mpr hI).toLp):ℝ→ℂ):=
        (Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hI)).symm
    rw[he]
    exact (BoundedContinuousFunction.continuous _).locallyIntegrable
  intro g hg hc
  let G:LinePacket:=(hc.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have H:=Lp.fourierInv_toTemperedDistribution_eq h
  have H':(∫x,(𝓕⁻ G) x*h x)=(∫x,G x*(𝓕⁻ h:Lp ℂ 2 (volume:Measure ℝ)) x):=by
    have hH:=congrArg (fun F:𝓢'(ℝ,ℂ)=>F G) H
    simpa only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] using hH
  rw[←lineFourierInv_pair _ hI G] at H'
  simpa [G,Complex.real_smul] using H'.symm

end
end R532.CFJLZSelection
