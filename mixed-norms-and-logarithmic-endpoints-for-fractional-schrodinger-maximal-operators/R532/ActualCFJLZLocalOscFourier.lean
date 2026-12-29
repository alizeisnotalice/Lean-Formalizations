module
public import R532.ActualCFJLZLocalOscExp
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset FourierTransform Filter LineDeriv
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2000000

abbrev LinePacket:=SchwartzMap ℝ ℂ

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

end
end R532.CFJLZSelection
