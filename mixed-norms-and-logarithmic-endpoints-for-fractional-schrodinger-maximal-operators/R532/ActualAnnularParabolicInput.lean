module
public import R532.ActualAnnularPhaseClass

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

/-- The literal angular Fourier convention of the preprint. -/
def angularFourier (f:ℝ→ℂ)(ξ:ℝ):ℂ:=
  ∫x,Complex.exp (↑(-x*ξ)*Complex.I)*f x

theorem angularFourier_eq (f:ℝ→ℂ)(ξ:ℝ):angularFourier f ξ=𝓕 f (ξ/(2*Real.pi)):=by
  rw[Real.fourier_real_eq_integral_exp_smul]
  unfold angularFourier
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    dsimp only
    rw[smul_eq_mul]
    congr 2
    field_simp [Real.pi_ne_zero]

def parabolicInput (f:ℝ→ℂ)(ν S:ℝ)(y:ℝ):ℂ:=
  Complex.exp (↑(-ν*(S*y))*Complex.I)*f (S*y)

theorem parabolicInput_measurable (f:ℝ→ℂ)(hf:Measurable f)(ν S:ℝ):
    Measurable (parabolicInput f ν S):=by
  unfold parabolicInput
  fun_prop

theorem parabolicInput_norm (f:ℝ→ℂ)(ν S y:ℝ):
    ‖parabolicInput f ν S y‖=‖f (S*y)‖:=by
  unfold parabolicInput
  rw[norm_mul,Complex.norm_exp]
  simp [Complex.mul_re]

theorem parabolicInput_power (f:ℝ→ℂ)(ν S p:ℝ)(hS:0<S):
    ∫y,‖parabolicInput f ν S y‖^p=S⁻¹*(∫y,‖f y‖^p):=by
  simp_rw[parabolicInput_norm]
  rw[Measure.integral_comp_mul_left (fun y=>‖f y‖^p) S,abs_of_pos (inv_pos.mpr hS),smul_eq_mul]

/-- Exact frequency transform of the original rescaled physical data,
including modulation. No frequency-cutoff premise. -/
theorem angularFourier_parabolicInput (f:ℝ→ℂ)(ν S η:ℝ)(hS:0<S):
    angularFourier (parabolicInput f ν S) η=(S⁻¹:ℂ)*angularFourier f (ν+η/S):=by
  unfold angularFourier parabolicInput
  have he:(fun x=>Complex.exp (↑(-x*η)*Complex.I)*(Complex.exp (↑(-ν*(S*x))*Complex.I)*f (S*x)))=
      (fun x=>Complex.exp (↑(-(S*x)*(ν+η/S))*Complex.I)*f (S*x)):=by
    funext x
    rw[←mul_assoc,←Complex.exp_add]
    congr 2
    push_cast
    field_simp [hS.ne']
    ring
  rw[he,Measure.integral_comp_mul_left (fun x=>Complex.exp (↑(-x*(ν+η/S))*Complex.I)*f x) S,
    abs_of_pos (inv_pos.mpr hS),Complex.real_smul]
  norm_cast

theorem angularFourier_integrable_bound (f:ℝ→ℂ)(ξ:ℝ):
    ‖angularFourier f ξ‖≤∫x,‖f x‖:=by
  unfold angularFourier
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by dsimp only;rw[norm_mul,Complex.norm_exp];simp [Complex.mul_re]
end
end R532
