module

public import Gap.Moving.PositiveIntegralSquare
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace YauGap.Moving

theorem ennreal_sqrt_sq (r : ℝ≥0∞) : (r^(1/2:ℝ))^2 = r := by
  rw [← ENNReal.rpow_mul_natCast,show (1/2:ℝ)*((2:ℕ):ℝ) = 1 by norm_num,ENNReal.rpow_one]

/-- The scalar Cauchy–Schwarz estimate on a joint log-time and physical
measure, in a form that uses the separate dimension-free moments. -/
theorem logTime_score_product {X : Type*} [MeasurableSpace X]
    {σ : Measure X} [SFinite σ] (T : ℝ) {L U V : ℝ → X → ℝ≥0∞}
    (hL : Measurable (Function.uncurry L)) (hU : Measurable (Function.uncurry U))
    (hV : Measurable (Function.uncurry V))
    (h : ∀ᵐ w ∂volume.restrict (Iic T), ∀ᵐ x ∂σ, (L w x)^2 ≤ U w x*V w x) :
    (∫⁻ w in Iic T, (∫⁻ x, L w x ∂σ)) ≤
      (∫⁻ w in Iic T, (∫⁻ x, U w x ∂σ))^(1/2:ℝ)*
        (∫⁻ w in Iic T, (∫⁻ x, V w x ∂σ))^(1/2:ℝ) := by
  let μ := volume.restrict (Iic T)
  let ℓ := Function.uncurry L
  let u := Function.uncurry U
  let v := Function.uncurry V
  have hMeas : MeasurableSet {q : ℝ × X | ℓ q ^ 2 ≤ u q*v q} :=
    measurableSet_le (hL.pow_const _) (hU.mul hV)
  have hPt : ∀ᵐ q ∂μ.prod σ, ℓ q ≤ (u q)^(1/2:ℝ)*(v q)^(1/2:ℝ) := by
    have h₀ : ∀ᵐ q ∂μ.prod σ, ℓ q^2 ≤ u q*v q := (Measure.ae_prod_iff_ae_ae hMeas).mpr h
    filter_upwards [h₀] with q hq
    have he : ℓ q^2 ≤ ((u q)^(1/2:ℝ)*(v q)^(1/2:ℝ))^2 := by
      rw [mul_pow,ennreal_sqrt_sq,ennreal_sqrt_sq]
      exact hq
    have hh := ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 1/2)
    simpa only [← ENNReal.rpow_natCast_mul,show ((2:ℕ):ℝ)*(1/2) = 1 by norm_num,ENNReal.rpow_one] using hh
  have hLin : (∫⁻ q, ℓ q ∂μ.prod σ) ≤ (∫⁻ q, u q ∂μ.prod σ)^(1/2:ℝ)*
      (∫⁻ q, v q ∂μ.prod σ)^(1/2:ℝ) :=
    (lintegral_mono_ae hPt).trans (ENNReal.lintegral_mul_norm_pow_le hU.aemeasurable hV.aemeasurable
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rwa [lintegral_prod _ hL.aemeasurable,lintegral_prod _ hU.aemeasurable,
    lintegral_prod _ hV.aemeasurable] at hLin

end YauGap.Moving
