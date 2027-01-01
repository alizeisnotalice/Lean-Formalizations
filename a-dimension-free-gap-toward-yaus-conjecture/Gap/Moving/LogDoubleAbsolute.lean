module

public import Gap.Moving.LogTimeFubini

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ENNReal

namespace YauGap.Moving

/-- A finite logarithmic absolute budget verifies both Fubini
integrability and the same bound for the integral of absolute values
of the signed spatial integrals. -/
theorem logDouble_absolute {X : Type*} [MeasurableSpace X]
    {μ : Measure ℝ} {σ : Measure X} [SFinite μ] [SFinite σ]
    {f : ℝ → X → ℝ} {F : ℝ × X → ℝ}
    (hF : Measurable F) (hEq : ∀ᵐ w ∂μ, ∀ᵐ x ∂σ, F (w,x) = f w x)
    {C : ℝ} (hC : 0 ≤ C)
    (h : (∫⁻ w,∫⁻ x,ENNReal.ofReal |f w x| ∂σ ∂μ) ≤ ENNReal.ofReal C) :
    (∀ᵐ w ∂μ, Integrable (f w) σ) ∧ Integrable (fun w => ∫ x,f w x ∂σ) μ ∧
    (∫ w,|∫ x,f w x ∂σ| ∂μ) ≤ C := by
  have hB : Measurable (fun z => ENNReal.ofReal ‖F z‖) := hF.norm.ennreal_ofReal
  have hEQ : (∫⁻ z,ENNReal.ofReal ‖F z‖ ∂μ.prod σ) =
      ∫⁻ w,∫⁻ x,ENNReal.ofReal |f w x| ∂σ ∂μ := by
    rw [lintegral_prod _ hB.aemeasurable]
    apply lintegral_congr_ae
    exact hEq.mono fun w hw => lintegral_congr_ae (hw.mono fun x hx =>
      congrArg (fun u : ℝ => ENNReal.ofReal |u|) hx)
  have hi : Integrable F (μ.prod σ) := by
    refine ⟨hF.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm F]
    exact (hEQ.trans_le h).trans_lt ENNReal.ofReal_lt_top
  have hi₁ : ∀ᵐ w ∂μ, Integrable (f w) σ :=
    hi.prod_right_ae.mp (hEq.mono fun _ he => fun hh => hh.congr he)
  have hi_eq : (fun w => ∫ x,F (w,x) ∂σ) =ᵐ[μ] (fun w => ∫ x,f w x ∂σ) :=
    hEq.mono fun _ he => integral_congr_ae he
  have hf : Integrable (fun w => ∫ x,f w x ∂σ) μ := hi.integral_prod_left.congr hi_eq
  refine ⟨hi₁,hf,?_⟩
  have h1 : (∫ w,|∫ x,f w x ∂σ| ∂μ) ≤ ∫ z,‖F z‖ ∂μ.prod σ := by
    rw [← integral_congr_ae (hi_eq.mono fun _ he => congrArg abs he),integral_prod _ hi.norm]
    apply integral_mono_ae hi.integral_prod_left.norm hi.norm.integral_prod_left
    exact ae_of_all _ fun w => norm_integral_le_integral_norm _
  apply h1.trans
  have h2 := ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun z => norm_nonneg (F z))
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp (h2.trans_le (hEQ.trans_le h))

end YauGap.Moving
