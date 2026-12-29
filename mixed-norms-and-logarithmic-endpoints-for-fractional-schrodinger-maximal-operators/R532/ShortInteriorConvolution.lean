module
public import R532.ShortInteriorEnvelopeScale
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInterior_fourier_bilin (f g:ℝ→ℂ)(hf:Integrable f)(hg:Integrable g):
    (∫ξ,(𝓕 f) ξ*g ξ)=∫x,f x*(𝓕 g) x:=by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg

theorem shortInteriorKernel_convolution (m:ℝ→ℂ)(hm:Integrable m)(g:GlideSchwartz)(x:ℝ):
    (∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(m η*(𝓕 g) η))=
    ∫y,shortInteriorKernel m (x-y)*g y:=by
  let F:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*m η
  have hF:Integrable F:=hm.bdd_mul (c:=1) (by fun_prop) (ae_of_all _ fun η=>by rw [Complex.norm_exp];simp [Complex.mul_re])
  have hH:=shortInterior_fourier_bilin (g:ℝ→ℂ) F g.integrable hF
  rw [SchwartzMap.fourier_coe] at hH
  have hE:∀y:ℝ,(𝓕 F) y=shortInteriorKernel m (x-y):=by
    intro y
    rw [Real.fourier_eq']
    unfold F shortInteriorKernel
    apply integral_congr_ae
    exact ae_of_all _ fun η=>by
      simp only [Real.inner_apply,smul_eq_mul]
      rw [←mul_assoc,←Complex.exp_add]
      congr 2
      push_cast
      ring
  simp_rw [hE] at hH
  calc
    _=∫η,(𝓕 g) η*F η:=by apply integral_congr_ae;exact ae_of_all _ fun η=>by unfold F;ring
    _=∫y,g y*shortInteriorKernel m (x-y):=hH
    _=_:=by apply integral_congr_ae;exact ae_of_all _ fun _=>mul_comm _ _

theorem shortInterior_convolution_domination (m:ℝ→ℂ)(hm:Integrable m)(K:ℝ→ℝ≥0∞)
    (g:GlideSchwartz)(hK:∀y,ENNReal.ofReal ‖shortInteriorKernel m y‖≤K y)(x:ℝ):
    ENNReal.ofReal ‖∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*(m η*(𝓕 g) η)‖≤
      shortInteriorConvolution K (fun y=>‖g y‖ₑ) x:=by
  rw [shortInteriorKernel_convolution m hm g x,ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  apply lintegral_mono
  intro y
  simp only [enorm_mul]
  simp only [ofReal_norm] at hK
  exact mul_le_mul_left (hK (x-y)) _

end
end R532
