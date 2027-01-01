module

public import Gap.Recovery.AnnulusAngleDensity
public import Gap.Recovery.AnnulusResidualWeighted

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Transfer Metric InnerProductSpace TensorProduct
open scoped ENNReal ContDiff Interval InnerProductSpace TensorProduct

/-- Integrating the product of the positive angular budget with the
residual normal-score bound gives one square root of the small parameter.
Here `M` is the first angular mass bound and `L` a pointwise upper bound
obtained from the same integrated positive heat budget. -/
theorem annulus_product_budget {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {a R q : X → ℝ} (ha : MemLp a 2 μ) (ha₁ : Integrable a μ) (hR : MemLp R 2 μ)
    {L M N D : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (ha₀ : 0 ≤ᵐ[μ] a) (hBound : ∀ᵐ x ∂μ, a x ≤ L)
    (hMass : (∫ x,a x ∂μ) ≤ M) (hRes : (∫ x,R x^2 ∂μ) ≤ D)
    (hq₀ : 0 ≤ᵐ[μ] q) (hqx : ∀ᵐ x ∂μ, q x ≤ N+|R x|)
    (hN : 0 ≤ N) :
    (∫ x,a x*q x ∂μ) ≤ N*M+Real.sqrt (L*M*D) := by
  have hH : Integrable (fun x => a x*|R x|) μ := by
    simpa only [Pi.mul_def,Real.norm_eq_abs] using (memLp_one_iff_integrable.mp (ha.mul hR.norm))
  have hSq := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).1 ha
  have hMoment := (integral_mono_ae hSq (ha₁.const_mul L)
    ((ha₀.and hBound).mono fun x hx => by
      change a x^2 ≤ L*a x
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hx.2 hx.1))
  change _ ≤ ∫ x,L*a x ∂μ at hMoment
  rw [integral_const_mul] at hMoment
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt ha hR
  have hEq : (∫ x,|a x| *|R x| ∂μ) = ∫ x,a x*|R x| ∂μ :=
    integral_congr_ae (ha₀.mono fun x hx => congrArg (· * |R x|) (abs_of_nonneg hx))
  rw [hEq] at hCS
  have hN' := integral_mono_of_nonneg ((ha₀.and hq₀).mono fun _ hx => mul_nonneg hx.1 hx.2)
    ((ha₁.const_mul N).add hH)
    ((ha₀.and hqx).mono fun _ hx => by
      have he := mul_le_mul_of_nonneg_left hx.2 hx.1
      simpa only [mul_add,mul_comm _ N,Pi.add_apply] using he)
  change _ ≤ ∫ x,N*a x+a x*|R x| ∂μ at hN'
  rw [integral_add (ha₁.const_mul N) hH,integral_const_mul] at hN'
  apply hN'.trans
  apply add_le_add (mul_le_mul_of_nonneg_left hMass hN)
  refine hCS.trans ((mul_le_mul (Real.sqrt_le_sqrt
    (hMoment.trans (mul_le_mul_of_nonneg_left hMass hL))) (Real.sqrt_le_sqrt hRes)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (mul_nonneg hL hM)]

end YauGap.Recovery
