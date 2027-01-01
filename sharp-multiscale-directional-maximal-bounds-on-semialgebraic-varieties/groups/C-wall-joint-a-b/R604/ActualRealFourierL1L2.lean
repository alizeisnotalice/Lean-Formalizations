module
public import R604.PublicPaperVocabulary
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
namespace R604
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap TemperedDistribution ContDiff
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: LinePacket
abbrev LineL2:=Lp ℂ 2 (volume:Measure ℝ)

def linePhase (s x:ℝ):ℂ:=Complex.exp ((2*Real.pi*s*x:ℝ)*Complex.I)

theorem linePhase_norm (s x:ℝ):‖linePhase s x‖=1:=by
  unfold linePhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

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
    exact ae_of_all _ fun z=>by simp [norm_mul,linePhase_norm]
  have hG:∀s:ℝ,(𝓕⁻ g) s=∫x,linePhase x s*g x:=by
    intro s
    rw [←SchwartzMap.fourierInv_coe]
    exact lineFourierInv_function (g:ℝ→ℂ) s
  simp_rw [lineFourierInv_function, hG, ←integral_const_mul, ←integral_mul_const]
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

/-- Actual L1/L2 physical Fourier inverse agreement. Source proof adapted
from independently audited PTZ R532 ActualAnnularFourierL1L2. -/
theorem lineFourierInv_L1L2 (h:LineL2)(hI:Integrable h):
    (𝓕⁻ h : LineL2) =ᵐ[volume] 𝓕⁻ (h:ℝ→ℂ):=by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕⁻ h)).locallyIntegrable (by norm_num)
  · have he:𝓕⁻ (h:ℝ→ℂ)=(Real.Lp.fourierTransformInv ((memLp_one_iff_integrable.mpr hI).toLp):ℝ→ℂ):=
        (Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hI)).symm
    rw[he]
    exact (BoundedContinuousFunction.continuous _).locallyIntegrable
  intro g hg hc
  let G:LinePacket:=(hc.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have H:=Lp.fourierInv_toTemperedDistribution_eq h
  have H':(∫x,(𝓕⁻ G) x*h x)=(∫x,G x*(𝓕⁻ h:LineL2) x):=by
    have hH:=congrArg (fun F:𝓢'(ℝ,ℂ)=>F G) H
    simpa only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] using hH
  rw[←lineFourierInv_pair _ hI G] at H'
  simpa [G,Complex.real_smul] using H'.symm

theorem lineFourierInv_toLp (h:ℝ→ℂ) (h₂:MemLp h 2) (h₁:Integrable h):
    (𝓕⁻ (h₂.toLp h) : LineL2) =ᵐ[volume] 𝓕⁻ h:=by
  have hi:Integrable (h₂.toLp h):=h₁.congr h₂.coeFn_toLp.symm
  have H:=lineFourierInv_L1L2 _ hi
  refine H.trans (Filter.Eventually.of_forall fun x=>?_)
  rw [Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_congr_ae h₂.coeFn_toLp _

end
end R604
