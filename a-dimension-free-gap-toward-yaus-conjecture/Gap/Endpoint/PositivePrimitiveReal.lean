module

public import Gap.Endpoint.PositivePrimitiveAlgebra

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Heat Selection
open scoped ENNReal

/-- The nonnegative and real representations agree in the direction
needed to apply weak angular estimates at the same heat time. -/
theorem real_primitive_le_of_positive_heat {n : ℕ} (hn : 0 < n) {F : Amb n → ℝ}
    (hF : ∀ᵐ x ∂round n, 0 ≤ F x) {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hJ : positiveHeatPrimitive n t F x ≤ ENNReal.ofReal C) :
    roundHeatPrimitive n t F x ≤ C := by
  unfold roundHeatPrimitive
  rw [intervalIntegral.integral_of_le ht.le]
  let g := fun r => heatApply (kernel n) r F x
  let μ := volume.restrict (Ioc (0:ℝ) t)
  change (∫ r,g r ∂μ) ≤ C
  by_cases hG : Integrable g μ
  · have hG₀ : ∀ᵐ r ∂μ, 0 ≤ g r :=
      (ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) t))).mono fun r hr =>
        round_heat_apply_nonnegative_ae hn hr.1 hx hF
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ofReal_integral_eq_lintegral_ofReal hG hG₀]
    exact hJ
  · rw [integral_undef hG]
    exact hC

end YauGap.Endpoint
