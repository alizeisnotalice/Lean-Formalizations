module

public import Gap.Recovery.RecoveryBracket
public import Gap.Angular.AngularIntegrals

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry
open scoped ENNReal

/-- Cauchy–Schwarz for the nonnegative area and square budgets in a
weighted recovery bracket. No finite mass assumption on the underlying
log-time measure is used. -/
theorem lintegral_recovery_sqrt_mul_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {F G : X → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF₀ : 0 ≤ᵐ[μ] F) (hG₀ : 0 ≤ᵐ[μ] G) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hFBound : (∫⁻ x,ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal B)
    (hGBound : (∫⁻ x,ENNReal.ofReal (G x) ∂μ) ≤ ENNReal.ofReal C) :
    (∫⁻ x,ENNReal.ofReal (Real.sqrt (F x)*Real.sqrt (G x)) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt B*Real.sqrt C) := by
  let f := fun x => Real.sqrt (F x)
  let g := fun x => Real.sqrt (G x)
  have hf : Measurable f := Real.continuous_sqrt.measurable.comp hF
  have hg : Measurable g := Real.continuous_sqrt.measurable.comp hG
  have hf₂ : (fun x => f x^2) =ᵐ[μ] F := hF₀.mono fun x hx => Real.sq_sqrt hx
  have hg₂ : (fun x => g x^2) =ᵐ[μ] G := hG₀.mono fun x hx => Real.sq_sqrt hx
  have hFI : Integrable F μ :=
    ⟨hF.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hF₀).2 (hFBound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hGI : Integrable G μ :=
    ⟨hG.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hG₀).2 (hGBound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hfLp : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (hFI.congr hf₂.symm)
  have hgLp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 (hGI.congr hg₂.symm)
  have hFG : Integrable (f*g) μ := hfLp.integrable_mul hgLp
  have hL : (∫ x,F x ∂μ) ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).1
    rwa [ofReal_integral_eq_lintegral_ofReal hFI hF₀]
  have hR : (∫ x,G x ∂μ) ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).1
    rwa [ofReal_integral_eq_lintegral_ofReal hGI hG₀]
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hfLp hgLp
  have h₁ (x : X) : |f x| = f x := abs_of_nonneg (Real.sqrt_nonneg _)
  have h₂ (x : X) : |g x| = g x := abs_of_nonneg (Real.sqrt_nonneg _)
  simp_rw [h₁,h₂] at hCS
  rw [integral_congr_ae hf₂,integral_congr_ae hg₂] at hCS
  change (∫⁻ x,ENNReal.ofReal ((f*g) x) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hFG (ae_of_all _ fun _ =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hL)
    (Real.sqrt_le_sqrt hR) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end YauGap.Recovery
