module
public import R604.PublicPaperVocabulary
public import R604.ActualBoundedMultiplier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
namespace R604
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap TemperedDistribution ContDiff InnerProductSpace
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: AmbientPacket

def ambientPhase {n:ℕ} (s x:Ambient n):ℂ:=Complex.exp ((2*Real.pi*⟪s,x⟫_ℝ:ℝ)*Complex.I)

theorem ambientPhase_norm {n:ℕ} (s x:Ambient n):‖ambientPhase s x‖=1:=by
  unfold ambientPhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem ambientFourierInv_function {n:ℕ} (f:Ambient n→ℂ)(x:Ambient n):
    (𝓕⁻ f) x=∫s,ambientPhase s x*f s:=by
  rw [Real.fourierInv_eq']
  rfl

theorem ambientFourierInv_pair {n:ℕ} (f:Ambient n→ℂ)(hf:Integrable f)(g:AmbientPacket n):
    (∫x,g x*(𝓕⁻ f) x)=∫s,(𝓕⁻ g) s*f s:=by
  have hprod:Integrable (fun z:Ambient n×Ambient n=>g z.1*f z.2)
      ((volume:Measure (Ambient n)).prod volume):=g.integrable.mul_prod hf
  have hp:Integrable (fun z:Ambient n×Ambient n=>g z.1*(ambientPhase z.2 z.1*f z.2))
      ((volume:Measure (Ambient n)).prod volume):=by
    apply hprod.mono (by
      have hm:Measurable (fun z:Ambient n×Ambient n=>ambientPhase z.2 z.1):=by unfold ambientPhase;fun_prop
      exact (g.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
        (hm.aestronglyMeasurable.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
    exact ae_of_all _ fun z=>by simp [norm_mul,ambientPhase_norm]
  have hG:∀s:Ambient n,(𝓕⁻ g) s=∫x,ambientPhase x s*g x:=by
    intro s
    rw [←SchwartzMap.fourierInv_coe]
    exact ambientFourierInv_function (g:Ambient n→ℂ) s
  simp_rw [ambientFourierInv_function,hG,←integral_const_mul,←integral_mul_const]
  calc
    _=∫s,∫x,g x*(ambientPhase s x*f s):=integral_integral_swap hp
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun s=>by
        apply integral_congr_ae
        exact ae_of_all _ fun x=>by
          dsimp only
          unfold ambientPhase
          rw [real_inner_comm s x]
          ring

/-- Actual L1/L2 physical Fourier inverse agreement. Source proof adapted
from independently audited PTZ R532 ActualAnnularFourierL1L2. -/
theorem ambientFourierInv_L1L2 {n:ℕ} (h:AmbientL2 n)(hI:Integrable h):
    (𝓕⁻ h : AmbientL2 n) =ᵐ[volume] 𝓕⁻ (h:Ambient n→ℂ):=by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕⁻ h)).locallyIntegrable (by norm_num)
  · have he:𝓕⁻ (h:Ambient n→ℂ)=(Real.Lp.fourierTransformInv ((memLp_one_iff_integrable.mpr hI).toLp):Ambient n→ℂ):=
        (Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hI)).symm
    rw[he]
    exact (BoundedContinuousFunction.continuous _).locallyIntegrable
  intro g hg hc
  let G:AmbientPacket n:=(hc.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have H:=Lp.fourierInv_toTemperedDistribution_eq h
  have H':(∫x,(𝓕⁻ G) x*h x)=(∫x,G x*(𝓕⁻ h:AmbientL2 n) x):=by
    have hH:=congrArg (fun F:𝓢'(Ambient n,ℂ)=>F G) H
    simpa only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] using hH
  rw[←ambientFourierInv_pair _ hI G] at H'
  simpa [G,Complex.real_smul] using H'.symm

theorem ambientFourierInv_toLp {n:ℕ} (h:Ambient n→ℂ) (h₂:MemLp h 2) (h₁:Integrable h):
    (𝓕⁻ (h₂.toLp h) : AmbientL2 n) =ᵐ[volume] 𝓕⁻ h:=by
  have hi:Integrable (h₂.toLp h):=h₁.congr h₂.coeFn_toLp.symm
  have H:=ambientFourierInv_L1L2 _ hi
  refine H.trans (Filter.Eventually.of_forall fun x=>?_)
  rw [Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_congr_ae h₂.coeFn_toLp _

end
end R604
