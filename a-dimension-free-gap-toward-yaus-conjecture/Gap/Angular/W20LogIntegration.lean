module

public import Gap.Angular.ActualSingleParetoW20

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

/-- Integrate the signed angular identity with its initial, dual,
mixed and curvature terms. -/
theorem angular_log_integral_bound {μ : Measure ℝ}
    {Full Cap Initial Curl Current Mixed Profile Curvature : ℝ → ℝ}
    {a b d m q : ℝ}
    (hInit : Integrable Initial μ) (hCurl : Integrable Curl μ) (hCurrent : Integrable Current μ)
    (hMixed : Integrable Mixed μ) (hProfile : Integrable Profile μ) (hCurv : Integrable Curvature μ)
    (hId : ∀ᵐ w ∂μ, Cap w = Initial w+(1/2)*Curl w+Current w-Mixed w+Curvature w)
    (hCap : (∫ w,Full w ∂μ) ≤ (∫ w,Cap w ∂μ)+a)
    (hInitCost : (∫ w,Initial w ∂μ) ≤ b)
    (hDualCost : (∫ w,|Curl w|+|Current w| ∂μ) ≤ d)
    (hMixedCost : (∫ w,Profile w ∂μ)-(∫ w,Mixed w ∂μ) ≤ m)
    (hCurvCost : (∫ w,|Curvature w| ∂μ) ≤ q) :
    (∫ w,Full w ∂μ)+(∫ w,Profile w ∂μ) ≤ a+b+d+m+q := by
  have hS := hInit.add (hCurl.const_mul (1/2:ℝ))
  have hS₁ := hS.add hCurrent
  have hS₂ := hS₁.sub hMixed
  have hI := integral_add hS₂ hCurv
  have hI₂ := integral_sub hS₁ hMixed
  have hI₁ := integral_add hS hCurrent
  have hI₀ := integral_add hInit (hCurl.const_mul (1/2:ℝ))
  simp only [Pi.add_apply,Pi.sub_apply] at hI hI₂ hI₁ hI₀
  rw [integral_congr_ae hId,hI,hI₂,hI₁,hI₀,integral_const_mul] at hCap
  have hLe := integral_mono ((hCurl.const_mul (1/2:ℝ)).add hCurrent) (hCurl.abs.add hCurrent.abs) (fun w => by
    change (1/2:ℝ)*Curl w+Current w ≤ |Curl w|+|Current w|
    have hb := le_abs_self (Curl w)
    have hc := abs_nonneg (Curl w)
    have hd := le_abs_self (Current w)
    linarith only [hb,hc,hd])
  have hLe' : (1/2:ℝ)*(∫ w,Curl w ∂μ)+(∫ w,Current w ∂μ) ≤ d := by
    have hE := integral_add (hCurl.const_mul (1/2:ℝ)) hCurrent
    rw [integral_const_mul] at hE
    exact hE.symm ▸ hLe.trans hDualCost
  have hCurvLe := (integral_mono hCurv hCurv.abs (fun w => le_abs_self _)).trans hCurvCost
  linarith only [hCap,hInitCost,hLe',hMixedCost,hCurvLe]

end YauGap.Geometry
