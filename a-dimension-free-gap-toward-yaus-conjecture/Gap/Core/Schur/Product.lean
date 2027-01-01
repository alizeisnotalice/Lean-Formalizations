module
public import Gap.Core.Schur.Bound
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Product sources with one integrated or external parameter -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace YauGap.Schur
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {τ : Measure Z} {R C : ℝ≥0∞} {K : X → Y → ℝ≥0∞}

variable [SFinite μ] [SFinite ν] [SFinite τ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Z × Y → E}
  {L : X → Z × Y → ℝ≥0∞}

theorem Bounds.product_integral (h : Bounds μ (τ.prod ν) L R C)
    (hR : R ≠ ⊤) (hC : C ≠ ⊤) (hf : StronglyMeasurable f)
    (hi : (∫⁻ q, ‖f q‖ₑ^2 ∂τ.prod ν) ≠ ⊤) :
    ∀ᵐ x ∂μ, Integrable (fun z => ∫ y, (L x (z,y)).toReal • f (z,y) ∂ν) τ ∧
      transform (τ.prod ν) L f x = ∫ z, ∫ y, (L x (z,y)).toReal • f (z,y) ∂ν ∂τ := by
  filter_upwards [h.integrable hR hC hf hi] with x hx
  exact ⟨hx.integral_prod_left, integral_prod _ hx⟩

theorem Bounds.product_square (h : Bounds μ (τ.prod ν) L R C)
    (hR : R ≠ ⊤) (hC : C ≠ ⊤) (hf : StronglyMeasurable f)
    (hi : (∫⁻ q, ‖f q‖ₑ^2 ∂τ.prod ν) ≠ ⊤) :
    (∫⁻ x, ‖∫ z, ∫ y, (L x (z,y)).toReal • f (z,y) ∂ν ∂τ‖ₑ^2 ∂μ) ≤
    R*C*(∫⁻ q, ‖f q‖ₑ^2 ∂τ.prod ν) := by
  apply le_trans _ (h.square hf)
  apply lintegral_mono_ae
  filter_upwards [h.product_integral hR hC hf hi] with x hx
  rw [hx.2]

theorem family_square {P : Z → X → Y → ℝ≥0∞}
    (h : ∀ᵐ z ∂τ, Bounds μ ν (P z) R C) (hf : StronglyMeasurable f) :
    (∫⁻ z, ∫⁻ x, ‖transform ν (P z) (fun y => f (z,y)) x‖ₑ^2 ∂μ ∂τ) ≤
    R*C*(∫⁻ q, ‖f q‖ₑ^2 ∂τ.prod ν) := by
  have hm := hf.eNorm.pow_const (2 : ℕ)
  rw [lintegral_prod _ hm.aemeasurable,← lintegral_const_mul _ (hm.lintegral_prod_right')]
  apply lintegral_mono_ae
  filter_upwards [h] with z hz
  exact hz.square (hf.comp_measurable (measurable_const.prodMk measurable_id))

end YauGap.Schur
