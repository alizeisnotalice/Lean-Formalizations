module

public import Gap.Angular.W16FullSum

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

/-- Interchanging the true positive Pareto averaging measure with the
outer time measure gives the absolute values after heat averaging. -/
theorem w16_mellin_jensen {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {f₃ f₁ : ℝ → X → ℝ}
    (hf₃ : Measurable (Function.uncurry f₃)) (hf₁ : Measurable (Function.uncurry f₁))
    (hI : Integrable (fun z : ℝ × X ↦ (96/z.1^97)*(|f₃ z.1 z.2|+|f₁ z.1 z.2|))
      ((volume.restrict (Ioi (1:ℝ))).prod ν)) :
    let g r := |∫ z in Ioi 1,(96/z^97)*f₃ z r|+|∫ z in Ioi 1,(96/z^97)*f₁ z r|
    Integrable g ν ∧ (∫ r,g r ∂ν) ≤ ∫ z in Ioi 1,(96/z^97)*(∫ r,|f₃ z r|+|f₁ z r| ∂ν) := by
  let μ := volume.restrict (Ioi (1:ℝ))
  let w (z : ℝ) := 96/z^97
  let F₃ (z : ℝ × X) := w z.1*f₃ z.1 z.2
  let F₁ (z : ℝ × X) := w z.1*f₁ z.1 z.2
  let B (z : ℝ × X) := w z.1*(|f₃ z.1 z.2|+|f₁ z.1 z.2|)
  have hw : Measurable w := measurable_const.div (measurable_id.pow_const 97)
  have hf₃m : Measurable F₃ := (hw.comp measurable_fst).mul hf₃
  have hf₁m : Measurable F₁ := (hw.comp measurable_fst).mul hf₁
  have hZe : ∀ᵐ z ∂μ, 1 < z := ae_restrict_mem measurableSet_Ioi
  have hZ : ∀ᵐ z ∂μ.prod ν, 1 < z.1 := (Measure.ae_prod_iff_ae_ae
    (measurableSet_lt measurable_const measurable_fst)).2 (hZe.mono fun z hz ↦ ae_of_all _ fun _ ↦ hz)
  have hNorm (z : ℝ × X) (hz : 1 < z.1) : ‖F₃ z‖+‖F₁ z‖ = B z := by
    have h : 0 ≤ w z.1 := by unfold w; have := zero_lt_one.trans hz; positivity
    unfold F₃ F₁ B
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg h,← mul_add]
  have hF₃I : Integrable F₃ (μ.prod ν) := hI.mono' hf₃m.aestronglyMeasurable (hZ.mono fun z hz ↦ (le_add_of_nonneg_right (norm_nonneg (F₁ z))).trans_eq (hNorm z hz))
  have hF₁I : Integrable F₁ (μ.prod ν) := hI.mono' hf₁m.aestronglyMeasurable (hZ.mono fun z hz ↦ (le_add_of_nonneg_left (norm_nonneg (F₃ z))).trans_eq (hNorm z hz))
  have hIabs : Integrable (fun r ↦ (∫ z,‖F₃ (z,r)‖ ∂μ)+(∫ z,‖F₁ (z,r)‖ ∂μ)) ν :=
    ((integrable_prod_iff' hF₃I.aestronglyMeasurable).1 hF₃I).2.add ((integrable_prod_iff' hF₁I.aestronglyMeasurable).1 hF₁I).2
  let g r := |∫ z,F₃ (z,r) ∂μ|+|∫ z,F₁ (z,r) ∂μ|
  have hG : Integrable g ν := hIabs.mono'
    (continuous_abs.measurable.comp hf₃m.stronglyMeasurable.integral_prod_left'.measurable |>.add
      (continuous_abs.measurable.comp hf₁m.stronglyMeasurable.integral_prod_left'.measurable)).aestronglyMeasurable
    (ae_of_all _ fun r ↦ by
      rw [Real.norm_of_nonneg (by unfold g; positivity)]
      exact add_le_add (norm_integral_le_integral_norm (fun z ↦ F₃ (z,r))) (norm_integral_le_integral_norm (fun z ↦ F₁ (z,r))))
  refine ⟨hG,?_⟩
  have hLe := integral_mono hG hIabs (fun r ↦
    add_le_add (norm_integral_le_integral_norm (fun z ↦ F₃ (z,r))) (norm_integral_le_integral_norm (fun z ↦ F₁ (z,r))))
  have he (F : ℝ × X → ℝ) (hF : Integrable F (μ.prod ν)) :
      ∫ r,∫ z,‖F (z,r)‖ ∂μ ∂ν = ∫ z,‖F z‖ ∂μ.prod ν := by rw [integral_prod_symm _ hF.norm]
  rw [integral_add ((integrable_prod_iff' hF₃I.aestronglyMeasurable).1 hF₃I).2
    ((integrable_prod_iff' hF₁I.aestronglyMeasurable).1 hF₁I).2,he F₃ hF₃I,he F₁ hF₁I,
    ← integral_add hF₃I.norm hF₁I.norm,integral_congr_ae (hZ.mono hNorm),integral_prod B hI] at hLe
  simpa only [B,integral_const_mul] using hLe

end YauGap.Geometry
