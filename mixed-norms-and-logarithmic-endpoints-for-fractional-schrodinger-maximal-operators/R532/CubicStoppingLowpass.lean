module
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
namespace R532
open MeasureTheory Set FourierTransform
open scoped SchwartzMap FourierTransform Convolution
noncomputable section

def cubicLowpassBump : ContDiffBump (0:ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def cubicLowpassCutoff : 𝓢(ℝ,ℂ) :=
  ((cubicLowpassBump.hasCompactSupport).comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp cubicLowpassBump.contDiff)

theorem cubicLowpassCutoff_one {x:ℝ}(hx:|x|≤1):cubicLowpassCutoff x=1:=by
  change (cubicLowpassBump x:ℂ)=1
  rw [cubicLowpassBump.one_of_mem_closedBall (by simpa [cubicLowpassBump,Real.dist_eq] using hx)]
  norm_num

theorem cubicLowpassCutoff_zero {x:ℝ}(hx:2≤|x|):cubicLowpassCutoff x=0:=by
  change (cubicLowpassBump x:ℂ)=0
  rw [cubicLowpassBump.zero_of_le_dist (by simpa [cubicLowpassBump,Real.dist_eq] using hx)]
  norm_num

def cubicScaleEquiv (s:ℝ)(hs:s≠0): ℝ≃L[ℝ]ℝ :=
  (LinearEquiv.smulOfNeZero ℝ ℝ s hs).toContinuousLinearEquiv

theorem cubicScaleEquiv_apply (s:ℝ)(hs:s≠0)(x:ℝ):cubicScaleEquiv s hs x=s*x:=rfl

def cubicLowpassKernel (s:ℝ)(hs:0<s):𝓢(ℝ,ℂ) :=
  s⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (cubicScaleEquiv s⁻¹ (inv_ne_zero hs.ne'))
    (𝓕⁻ cubicLowpassCutoff)

theorem cubicLowpassKernel_apply (s:ℝ)(hs:0<s)(x:ℝ):
    cubicLowpassKernel s hs x=s⁻¹ • (𝓕⁻ cubicLowpassCutoff) (s⁻¹*x):=rfl

theorem cubicLowpassKernel_fourier (s:ℝ)(hs:0<s)(ξ:ℝ):
    (𝓕 (cubicLowpassKernel s hs)) ξ=cubicLowpassCutoff (s*ξ):=by
  rw [←SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  simp_rw [cubicLowpassKernel_apply]
  let g:ℝ→ℂ:=fun y=>Complex.exp (↑(-2*Real.pi*y*(s*ξ))*Complex.I) • (𝓕⁻ cubicLowpassCutoff) y
  have h: (fun x:ℝ=>Complex.exp (↑(-2*Real.pi*x*ξ)*Complex.I) • (s⁻¹ • (𝓕⁻ cubicLowpassCutoff) (s⁻¹*x))) =
      (fun x:ℝ=>s⁻¹ • g (s⁻¹*x)):=by
    funext x
    have H:-2*Real.pi*x*ξ = -2*Real.pi*(s⁻¹*x)*(s*ξ):=by field_simp [hs.ne']
    rw [H,smul_comm]
  rw [h,integral_smul,Measure.integral_comp_inv_mul_left,abs_of_pos hs,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  change (∫ y:ℝ,Complex.exp (↑(-2*Real.pi*y*(s*ξ))*Complex.I) • (𝓕⁻ cubicLowpassCutoff) y) = _
  rw [←Real.fourier_real_eq_integral_exp_smul,SchwartzMap.fourier_coe];simp

theorem cubicLowpass_prefix (s:ℝ)(hs:0<s)(f g:𝓢(ℝ,ℂ))
    (hf:∀ξ,1 < |s*ξ|→(𝓕 f) ξ=0)
    (hg:∀ξ,|s*ξ| < 2→(𝓕 g) ξ=0):
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (f+g) (cubicLowpassKernel s hs)=f:=by
  apply_fun (fun f:𝓢(ℝ,ℂ)=>𝓕 f) using (by
    intro a b h; simpa using congrArg (fun f:𝓢(ℝ,ℂ)=>𝓕⁻ f) h)
  ext ξ
  change (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (f+g) (cubicLowpassKernel s hs))) ξ = (𝓕 f) ξ
  rw [SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply_apply,cubicLowpassKernel_fourier,FourierTransform.fourier_add]
  change ((𝓕 f) ξ+(𝓕 g) ξ)*cubicLowpassCutoff (s*ξ)=(𝓕 f) ξ
  by_cases h₁:|s*ξ|≤1
  · rw [cubicLowpassCutoff_one h₁,hg ξ (by linarith),add_zero,mul_one]
  · rw [hf ξ (lt_of_not_ge h₁),zero_add]
    by_cases h₂:|s*ξ| < 2
    · rw [hg ξ h₂,zero_mul]
    · rw [cubicLowpassCutoff_zero (le_of_not_gt h₂),mul_zero]

end
end R532
