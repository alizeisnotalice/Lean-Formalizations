module
public import R532.ActualAnnularCutoffOperator

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap ComplexConjugate InnerProductSpace
noncomputable section

theorem lintegral_norm_nat_pow {α:Type*}[MeasurableSpace α]{μ:Measure α}{f:α→ℂ}{n:ℕ}
    (h:Integrable (fun x=>‖f x‖^n) μ):
    (∫⁻x,‖f x‖ₑ^n∂μ)=ENNReal.ofReal (∫x,‖f x‖^n∂μ):=by
  rw[ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x=>by positivity)]
  apply lintegral_congr
  intro x
  rw[ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

theorem lineSharpOperator_four_power {a r:ℝ}(hr:0<r)(f:LineL2):
    (∫⁻x,‖lineSharpOperator a r f x‖ₑ^(4:ℝ))≤64*annularKernelL1^(4:ℝ)*(∫⁻x,‖f x‖ₑ^(4:ℝ)):=by
  have hI:=lineInv_fourth_integrable (lineSharpFrequency_mem a r f) (lineSharpFrequency_integrable a r f)
  have hJ:=lineInv_fourth_integrable (lineCutoffFrequency_mem a r f) (lineCutoffFrequency_integrable (a:=a) hr f)
  have H:=lineInterval_L4 (lineCutoffFrequency_mem a r f) (lineCutoffFrequency_integrable (a:=a) hr f)
    (a:=a-r/2) (b:=a+r/2) (by linarith: a-r/2≤a+r/2)
  rw[←lineSharpFrequency_eq hr f] at H
  have H':(∫⁻x,‖lineSharpOperator a r f x‖ₑ^(4:ℝ))≤64*(∫⁻x,‖lineSmoothOperator a r f x‖ₑ^(4:ℝ)):=by
    simp only [show (4:ℝ)=(4:ℕ) by norm_num,ENNReal.rpow_natCast,lineSharpOperator,lineSmoothOperator]
    rw[lintegral_norm_nat_pow hI,lintegral_norm_nat_pow hJ,←ENNReal.ofReal_ofNat,
      ←ENNReal.ofReal_mul (by norm_num:0≤(64:ℝ))]
    exact ENNReal.ofReal_le_ofReal H
  exact H'.trans (by rw[mul_assoc];gcongr;exact lineSmoothOperator_power hr (by norm_num) f)

theorem lineSharpOperator_ae (a r:ℝ)(f:LineL2):
    (𝓕⁻ ((lineSharpFrequency_mem a r f).toLp _):LineL2)=ᵐ[volume]lineSharpOperator a r f:=
  lineInv_toLp _ (lineSharpFrequency_integrable a r f)

theorem lineSharpOperator_two_power (a r:ℝ)(f:LineL2):
    (∫⁻x,‖lineSharpOperator a r f x‖ₑ^(2:ℝ))≤∫⁻x,‖f x‖ₑ^(2:ℝ):=by
  let h:LineL2:=(lineSharpFrequency_mem a r f).toLp _
  have H:‖h‖≤‖(𝓕 f:LineL2)‖:=by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(lineSharpFrequency_mem a r f).coeFn_toLp] with x hx
    change h x=_ at hx
    rw[hx,lineSharpFrequency]
    by_cases H:x∈Ioc (a-r/2) (a+r/2) <;> simp [H]
  have Hnorm:‖(𝓕⁻ h:LineL2)‖≤‖f‖:=by
    have H1:=Lp.norm_fourier_eq (𝓕⁻ h:LineL2)
    rw[fourier_fourierInv_eq] at H1
    rwa[H1,Lp.norm_fourier_eq] at H
  have he: (∫⁻x,‖lineSharpOperator a r f x‖ₑ^(2:ℝ))=(∫⁻x,‖(𝓕⁻ h:LineL2) x‖ₑ^(2:ℝ)):=by
    apply lintegral_congr_ae
    filter_upwards [lineSharpOperator_ae a r f] with x hx
    rw[hx]
  rw[he]
  simp only [show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast]
  rw[lintegral_norm_nat_pow ((Lp.memLp (𝓕⁻ h:LineL2)).integrable_norm_pow (by norm_num)),
    lintegral_norm_nat_pow ((Lp.memLp f).integrable_norm_pow (by norm_num)),
    ←frequencyL2_norm_sq,←frequencyL2_norm_sq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) Hnorm 2)

end
end R532.CFJLZSelection
