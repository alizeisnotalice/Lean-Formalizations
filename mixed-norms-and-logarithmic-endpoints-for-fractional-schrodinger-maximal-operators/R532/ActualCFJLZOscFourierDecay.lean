module
public import R532.ActualCFJLZOscAmplitude

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter LineDeriv
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2000000

def lineDiffPacket (f:LinePacket):ℕ→LinePacket
  | 0=>f
  | n+1=>LineDeriv.lineDerivOp (1:ℝ) (lineDiffPacket f n)

theorem lineDiffPacket_apply (f:LinePacket)(n:ℕ)(x:ℝ):
    lineDiffPacket f n x=iteratedDeriv n f x:=by
  induction n generalizing x with
  | zero=>simp [lineDiffPacket]
  | succ n ih=>
    rw [lineDiffPacket,SchwartzMap.lineDerivOp_apply_eq_fderiv,fderiv_apply_one_eq_deriv,iteratedDeriv_succ]
    have he:(lineDiffPacket f n:ℝ→ℂ)=iteratedDeriv n f:=funext ih
    rw [he]

theorem lineDiffPacket_fourierInv_norm (f:LinePacket)(n:ℕ)(x:ℝ):
    ‖𝓕⁻ (lineDiffPacket f n) x‖=(2*Real.pi*|x|)^n*‖𝓕⁻ f x‖:=by
  induction n with
  | zero=>simp [lineDiffPacket]
  | succ n ih=>
    rw [lineDiffPacket,SchwartzMap.fourierInv_lineDerivOp_eq,SchwartzMap.smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp only [Complex.real_smul,norm_smul,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,Real.inner_apply,abs_mul,abs_one,abs_of_nonneg Real.pi_pos.le,Complex.norm_ofNat]
    rw [ih,pow_succ]
    ring

def linePhase (g t:ℝ):ℂ:=Complex.exp ((↑(2*Real.pi*g*t):ℂ)*Complex.I)

@[simp] theorem linePhase_norm (g t:ℝ):‖linePhase g t‖=1:=by simp [linePhase,Complex.norm_exp]

theorem lineFourierInv_integral (f:LinePacket)(x:ℝ):𝓕⁻ f x=∫s,linePhase s x*f s:=by
  rw [←SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [linePhase,Real.inner_apply,smul_eq_mul]
  congr 2
  push_cast
  ring

theorem lineFourierInv_norm_le_L1 (f:LinePacket)(x:ℝ):
    ‖𝓕⁻ f x‖ ≤ ∫s,‖f s‖:=by
  rw [lineFourierInv_integral]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [norm_mul])

theorem lineFourierInv_derivative_bound (f:LinePacket)(n:ℕ)(x:ℝ):
    (2*Real.pi*|x|)^n*‖𝓕⁻ f x‖ ≤ ∫s,‖iteratedDeriv n f s‖:=by
  rw [←lineDiffPacket_fourierInv_norm]
  simpa only [lineDiffPacket_apply] using lineFourierInv_norm_le_L1 (lineDiffPacket f n) x

theorem compactOscAmplitude_inv_bound (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2){M:ℝ}(hM:0 ≤ M)(n:ℕ):
    ∃C:ℝ,0 ≤ C ∧ ∀(g:ℝ→ℂ)(hg:ContDiff ℝ ∞ g)(t x:ℝ),
      (∀y∈Icc (-2:ℝ) 2,(g y).re=0) →
      (∀y∈Icc (-2:ℝ) 2,∀j:ℕ,1 ≤ j → j ≤ n → ‖iteratedDeriv j g y‖ ≤ M) →
      |x|^n*‖𝓕⁻ (compactOscAmplitude q hq g hg t) x‖ ≤ C*(1+|t|)^n :=by
  obtain ⟨C,hC,h⟩:=compactOscAmplitude_L1_derivative q hq hS hM n
  have hπ:0 < (2*Real.pi)^n:=pow_pos (by positivity) _
  refine ⟨C/(2*Real.pi)^n,div_nonneg hC hπ.le,?_⟩
  intro g hg t x hr hb
  have hh: (2*Real.pi*|x|)^n*‖𝓕⁻ (compactOscAmplitude q hq g hg t) x‖ ≤ C*(1+|t|)^n:=
    (lineFourierInv_derivative_bound _ n x).trans (h g hg t hr hb)
  rw [mul_pow] at hh
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hπ).2
  nlinarith only [hh]

theorem compactOscAmplitude_inv_trivial (q:LinePacket)(hq:HasCompactSupport (q:ℝ→ℂ))
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)(g:ℝ→ℂ)(hg:ContDiff ℝ ∞ g)
    (t x:ℝ)(hr:∀y∈Icc (-2:ℝ) 2,(g y).re=0):
    ‖𝓕⁻ (compactOscAmplitude q hq g hg t) x‖ ≤ ∫s,‖q s‖:=by
  apply (lineFourierInv_norm_le_L1 _ _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy:y∈Icc (-2:ℝ) 2
  · simp [norm_mul,oscMultiplier_norm t y (hr y hy)]
  · have hz:q y=0:=by by_contra h; exact hy (hS h)
    simp [hz]

end
end R532.Decoupling
