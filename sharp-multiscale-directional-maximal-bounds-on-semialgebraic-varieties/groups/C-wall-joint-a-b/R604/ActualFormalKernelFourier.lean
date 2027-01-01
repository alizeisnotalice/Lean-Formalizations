module
public import R604.ActualAmbientFourierL1L2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
namespace R604
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

def formalKernelSymbol {n s:ℕ} (L:Ambient s→L[ℝ] Ambient n) (K:AmbientPacket s):BoundedFrequencySymbol n where
  value ξ:=(𝓕 K) (L.adjoint ξ)
  measurable:=(𝓕 K).continuous.measurable.comp L.adjoint.continuous.measurable
  bound:=∫t,‖K t‖
  bounded ξ:=by
    rw [←SchwartzMap.fourier_coe]
    exact Real.norm_fourier_le_integral_norm _ _

theorem formalKernel_phase {n s:ℕ} (L:Ambient s→L[ℝ] Ambient n)
    (ξ x:Ambient n) (t:Ambient s):
    ambientPhase ξ (x-L t)=ambientPhase ξ x*
      Complex.exp ((↑(-2*Real.pi*⟪t,L.adjoint ξ⟫_ℝ))*Complex.I):=by
  unfold ambientPhase
  rw [inner_sub_right,←L.adjoint_inner_left,real_inner_comm (L.adjoint ξ) t,←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Genuine Fourier identity for the physical pushforward kernel,
including rank-deficient L.  This is an exact Fubini calculation on
the formal parameter space; no inverse of L is needed. -/
theorem formalKernel_fourierInv {n s:ℕ} (L:Ambient s→L[ℝ] Ambient n)
    (K:AmbientPacket s) (f:AmbientPacket n) (x:Ambient n):
    (∫t,K t*f (x-L t))=
      (𝓕⁻ (fun ξ=>(formalKernelSymbol L K).value ξ*(𝓕 f) ξ)) x:=by
  have hF:∀y:Ambient n,f y=∫ξ,ambientPhase ξ y*(𝓕 f) ξ:=by
    intro y
    calc
      _=(𝓕⁻ (𝓕 f)) y:=by rw [fourierInv_fourier_eq]
      _=_:=by rw [←SchwartzMap.fourierInv_coe];exact ambientFourierInv_function (𝓕 f:AmbientPacket n) y
  simp_rw [hF,←integral_const_mul]
  have hBase:Integrable (fun z:Ambient s×Ambient n=>K z.1*(𝓕 f) z.2)
      ((volume:Measure (Ambient s)).prod volume):=K.integrable.mul_prod (𝓕 f).integrable
  have hIntegrable:Integrable (fun z:Ambient s×Ambient n=>K z.1*(ambientPhase z.2 (x-L z.1)*(𝓕 f) z.2))
      ((volume:Measure (Ambient s)).prod volume):=by
    apply hBase.mono
    · have hMeas:Measurable (fun z:Ambient s×Ambient n=>ambientPhase z.2 (x-L z.1)):=by unfold ambientPhase;fun_prop
      exact (K.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
        (hMeas.aestronglyMeasurable.mul ((𝓕 f).continuous.measurable.comp measurable_snd).aestronglyMeasurable)
    · exact ae_of_all _ fun z=>by simp [norm_mul,ambientPhase_norm]
  rw [integral_integral_swap hIntegrable,ambientFourierInv_function]
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hEq:∀t,K t*(ambientPhase ξ (x-L t)*(𝓕 f) ξ)=
      (ambientPhase ξ x*(𝓕 f) ξ)*
        (Complex.exp ((↑(-2*Real.pi*⟪t,L.adjoint ξ⟫_ℝ))*Complex.I)*K t):=by
    intro t
    rw [formalKernel_phase]
    ring
  simp_rw [hEq,integral_const_mul]
  have hK:(∫t,Complex.exp ((↑(-2*Real.pi*⟪t,L.adjoint ξ⟫_ℝ))*Complex.I)*K t)=
      (formalKernelSymbol L K).value ξ:=by
    change _=(𝓕 K) (L.adjoint ξ)
    rw [←SchwartzMap.fourier_coe,Real.fourier_eq']
    rfl
  rw [hK]
  ring

theorem formalKernel_actualMultiplier_ae {n s:ℕ} (L:Ambient s→L[ℝ] Ambient n)
    (K:AmbientPacket s) (f:AmbientPacket n):
    (actualBoundedMultiplier (formalKernelSymbol L K) (f.toLp 2):Ambient n→ℂ)=ᵐ[volume]
      fun x=>∫t,K t*f (x-L t):=by
  let m:=formalKernelSymbol L K
  let g:=fun ξ:Ambient n=>m.value ξ*(𝓕 f) ξ
  have hG:MemLp g 2 volume:=by
    apply ((𝓕 f).memLp 2 (by norm_num) (μ:=volume)).of_le_mul (m.measurable.aestronglyMeasurable.mul (𝓕 f).continuous.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun ξ=>by change ‖m.value ξ*(𝓕 f) ξ‖≤_;rw [norm_mul];exact mul_le_mul_of_nonneg_right (m.bounded ξ) (norm_nonneg _))
  have hI:Integrable g (volume:Measure (Ambient n)):=by
    have H:Integrable (fun ξ:Ambient n=>‖(𝓕 f) ξ‖) volume:=(SchwartzMap.integrable (𝓕 f)).norm
    apply (H.const_mul m.bound).mono'
      (m.measurable.aestronglyMeasurable.mul (𝓕 f).continuous.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun ξ=>by change ‖m.value ξ*(𝓕 f) ξ‖≤_;rw [norm_mul];exact mul_le_mul_of_nonneg_right (m.bounded ξ) (norm_nonneg _))
  have hEq:actualBoundedMultiplier m (f.toLp 2)=(𝓕⁻ (hG.toLp g):AmbientL2 n):=by
    apply (Lp.fourierTransformₗᵢ (Ambient n) ℂ).injective
    change (𝓕 (actualBoundedMultiplier m (f.toLp 2)):AmbientL2 n)=𝓕 (𝓕⁻ (hG.toLp g))
    rw [actualBoundedMultiplier_fourier,fourier_fourierInv_eq,SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [boundedFrequencyMul_ae m ((𝓕 f).toLp 2),hG.coeFn_toLp,
      (𝓕 f).coeFn_toLp (p:=2) (μ:=volume) (by norm_num)] with ξ h h' hf
    rw [h,h',hf]
  rw [hEq]
  exact (ambientFourierInv_toLp g hG hI).trans (Filter.Eventually.of_forall (fun x=>(formalKernel_fourierInv L K f x).symm))

end
end R604
