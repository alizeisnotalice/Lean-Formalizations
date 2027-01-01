module

public import Gap.Recovery.RecoveryBracketCauchy

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory
open scoped ENNReal

/-- The derivative and corrected-tensor parts of the detector are
integrated against the same positive bracket law. Their product costs
use the global area budget once. -/
theorem lintegral_recovery_detector_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F A D Z E : X → ℝ}
    (hA : Measurable A) (hD : Measurable D) (hZ : Measurable Z)
    (hA₀ : 0 ≤ᵐ[μ] A) (hD₀ : 0 ≤ᵐ[μ] D) (hZ₀ : 0 ≤ᵐ[μ] Z) (hE₀ : 0 ≤ᵐ[μ] E)
    {a P Q R S : ℝ} (ha : 0 ≤ a) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hAb : (∫⁻ x,ENNReal.ofReal (A x) ∂μ) ≤ ENNReal.ofReal P)
    (hDb : (∫⁻ x,ENNReal.ofReal (D x) ∂μ) ≤ ENNReal.ofReal Q)
    (hZb : (∫⁻ x,ENNReal.ofReal (Z x) ∂μ) ≤ ENNReal.ofReal R)
    (hEb : (∫⁻ x,ENNReal.ofReal (E x) ∂μ) ≤ ENNReal.ofReal S)
    (hTest : ∀ᵐ x ∂μ, F x ≤ a*(Real.sqrt (A x)*Real.sqrt (D x))+
      Real.sqrt (A x)*Real.sqrt (Z x)+E x) :
    (∫⁻ x,ENNReal.ofReal (F x) ∂μ) ≤
      ENNReal.ofReal (a*(Real.sqrt P*Real.sqrt Q)+Real.sqrt P*Real.sqrt R+S) := by
  let U := fun x => ENNReal.ofReal (Real.sqrt (A x)*Real.sqrt (D x))
  let V := fun x => ENNReal.ofReal (Real.sqrt (A x)*Real.sqrt (Z x))
  have hU : Measurable U := ((Real.continuous_sqrt.measurable.comp hA).mul
    (Real.continuous_sqrt.measurable.comp hD)).ennreal_ofReal
  have hV : Measurable V := ((Real.continuous_sqrt.measurable.comp hA).mul
    (Real.continuous_sqrt.measurable.comp hZ)).ennreal_ofReal
  have hUb := lintegral_recovery_sqrt_mul_le μ hA hD hA₀ hD₀ hP hQ hAb hDb
  have hVb := lintegral_recovery_sqrt_mul_le μ hA hZ hA₀ hZ₀ hP hR hAb hZb
  have hTest₀ : ∀ᵐ x ∂μ, ENNReal.ofReal (F x) ≤ ENNReal.ofReal a*U x+V x+ENNReal.ofReal (E x) := by
    filter_upwards [hTest,hE₀] with x hx he
    refine (ENNReal.ofReal_le_ofReal hx).trans_eq ?_
    have h₁ := mul_nonneg (Real.sqrt_nonneg (A x)) (Real.sqrt_nonneg (D x))
    have h₂ := mul_nonneg (Real.sqrt_nonneg (A x)) (Real.sqrt_nonneg (Z x))
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg ha h₁) h₂) he,
      ENNReal.ofReal_add (mul_nonneg ha h₁) h₂,ENNReal.ofReal_mul ha]
  refine (lintegral_mono_ae hTest₀).trans ?_
  have hA₁ : 0 ≤ a*(Real.sqrt P*Real.sqrt Q) := by positivity
  have hA₂ : 0 ≤ Real.sqrt P*Real.sqrt R := by positivity
  rw [lintegral_add_left (show Measurable (fun x => ENNReal.ofReal a*U x+V x)
      from (hU.const_mul _).add hV),lintegral_add_left (show Measurable (fun x => ENNReal.ofReal a*U x)
      from hU.const_mul _),lintegral_const_mul _ hU,
    ENNReal.ofReal_add (add_nonneg hA₁ hA₂) hS,ENNReal.ofReal_add hA₁ hA₂,ENNReal.ofReal_mul ha]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hUb bot_le) hVb) hEb

end YauGap.Recovery
