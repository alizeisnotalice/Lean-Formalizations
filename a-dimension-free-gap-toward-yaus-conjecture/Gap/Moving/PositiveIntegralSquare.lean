module

public import Gap.Moving.MovingScoreCS
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace YauGap.Moving

private theorem ENNReal_sq_sqrt (r : ℝ≥0∞) : (r^(1/2 : ℝ))^2 = r := by
  rw [← ENNReal.rpow_mul_natCast,show (1/2:ℝ)*((2:ℕ):ℝ) = 1 by norm_num,ENNReal.rpow_one]

/-- Cauchy–Schwarz for the square of an integrated vector with two
nonnegative product majorants, retaining extended-valued moments. -/
theorem ofReal_norm_integral_sq_le_two_score_products {Ω H : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} {Z₁ Z₂ : Ω → H} {a₁ b₁ a₂ b₂ : Ω → ℝ≥0∞}
    (ha₁ : AEMeasurable a₁ μ) (hb₁ : AEMeasurable b₁ μ)
    (ha₂ : AEMeasurable a₂ μ) (hb₂ : AEMeasurable b₂ μ)
    (h₁ : ∀ᵐ x ∂μ, ENNReal.ofReal (‖Z₁ x‖^2) ≤ a₁ x*b₁ x)
    (h₂ : ∀ᵐ x ∂μ, ENNReal.ofReal (‖Z₂ x‖^2) ≤ a₂ x*b₂ x) :
    ENNReal.ofReal (‖∫ x, Z₁ x+Z₂ x ∂μ‖^2) ≤
      4*((∫⁻ x, a₁ x ∂μ)*(∫⁻ x, b₁ x ∂μ)+(∫⁻ x, a₂ x ∂μ)*(∫⁻ x, b₂ x ∂μ)) := by
  let Q (a b : Ω → ℝ≥0∞) := fun x => (a x)^(1/2:ℝ)*(b x)^(1/2:ℝ)
  let S (a b : Ω → ℝ≥0∞) := (∫⁻ x, a x ∂μ)^(1/2:ℝ)*(∫⁻ x, b x ∂μ)^(1/2:ℝ)
  have hQ (Y : Ω → H) (a b : Ω → ℝ≥0∞)
      (h : ∀ᵐ x ∂μ, ENNReal.ofReal (‖Y x‖^2) ≤ a x*b x) :
      ∀ᵐ x ∂μ, ENNReal.ofReal ‖Y x‖ ≤ Q a b x := by
    filter_upwards [h] with x hx
    have he : (ENNReal.ofReal ‖Y x‖)^2 ≤ (Q a b x)^2 := by
      change (ENNReal.ofReal ‖Y x‖)^2 ≤ ((a x)^(1/2:ℝ)*(b x)^(1/2:ℝ))^2
      rwa [← ENNReal.ofReal_pow (norm_nonneg _),mul_pow,ENNReal_sq_sqrt,ENNReal_sq_sqrt]
    have hh := ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 1/2)
    simpa only [← ENNReal.rpow_natCast_mul,show ((2:ℕ):ℝ)*(1/2) = 1 by norm_num,ENNReal.rpow_one] using hh
  have hM : AEMeasurable (Q a₁ b₁) μ := (ha₁.pow_const _).mul (hb₁.pow_const _)
  have hNorm : ENNReal.ofReal ‖∫ x, Z₁ x+Z₂ x ∂μ‖ ≤ S a₁ b₁+S a₂ b₂ := by
    have h := norm_integral_le_lintegral_norm (μ := μ) (fun x => Z₁ x+Z₂ x)
    refine ((ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le).trans ?_
    have hLe : (∫⁻ x, ENNReal.ofReal ‖Z₁ x+Z₂ x‖ ∂μ) ≤ ∫⁻ x, (Q a₁ b₁ x+Q a₂ b₂ x) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hQ _ _ _ h₁,hQ _ _ _ h₂] with x hx₁ hx₂
      exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans (ENNReal.ofReal_add_le.trans (add_le_add hx₁ hx₂))
    refine hLe.trans ?_
    rw [lintegral_add_left' hM]
    exact add_le_add (ENNReal.lintegral_mul_norm_pow_le ha₁ hb₁
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (ENNReal.lintegral_mul_norm_pow_le ha₂ hb₂
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  refine (pow_le_pow_left hNorm 2).trans ?_
  have ht := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (p := 2) (S a₁ b₁) (S a₂ b₂) (by norm_num)
  simp only [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] at ht
  have h := ht
  simp only [S,mul_pow,ENNReal_sq_sqrt] at h
  convert h using 1 <;> norm_num

end YauGap.Moving
