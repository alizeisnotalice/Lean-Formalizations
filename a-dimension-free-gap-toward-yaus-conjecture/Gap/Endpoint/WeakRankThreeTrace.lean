module

public import Gap.Endpoint.PhysicalRankThreeMultiplier
public import Gap.Endpoint.WeakPositiveTrace

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery
open scoped ContDiff ENNReal

/-- Positive heat primitive trace on tangent three-tensors for a weak
integrable density. This permits the squared second-marker residual
as the density in (P:26). -/
theorem round_positive_trace_rankThree_integrable {n : ℕ} (hn : 0 < n)
    {F : Amb n → ℝ} (hF : Integrable F (round n)) (hF₀ : ∀ᵐ y ∂round n, 0 ≤ F y)
    {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (hHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t F x ≤ ENNReal.ofReal B)
    {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y) (hTan : TangentRankThree Y) :
    (∫ x,F x*‖Y x‖^2 ∂round n) ≤ B/(1-Real.exp (-1))*
      (∫ x,t⁻¹*‖Y x‖^2+2*rankThreeGradientSq Y x ∂round n) := by
  let μ := round n
  let b := EuclideanSpace.single (0 : Fin (n+2)) (1:ℝ)
  let d x := Real.sqrt (F x) • b
  let C := B/(1-Real.exp (-1))
  have hC : 0 ≤ C := div_nonneg hB
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  have hdb : (fun x => ‖d x‖^2) =ᵐ[μ] F := hF₀.mono fun x hx => by
    have hb : ‖b‖ = 1 := by simp [b]
    change ‖d x‖^2=F x
    rw [show d x = Real.sqrt (F x) • b from rfl,norm_smul,hb,mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hx]
  have hd : MemLp d 2 μ := (memLp_two_iff_integrable_sq_norm
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hF.aestronglyMeasurable).smul aestronglyMeasurable_const)).mpr
      (hF.congr hdb.symm)
  have hMul (Z : Amb n → ℝ) (hZ : ContDiff ℝ ∞ Z) :
      (∫ x,Z x^2*‖d x‖^2 ∂μ) ≤ C*(∫ x,t⁻¹*(Z x)^2+‖gradS Z x‖^2 ∂μ) := by
    have he : (∫ x,Z x^2*‖d x‖^2 ∂μ) = ∫ x,F x*Z x^2 ∂μ :=
      integral_congr_ae (hdb.mono fun x hx => by change Z x^2*‖d x‖^2 = F x*Z x^2; rw [show ‖d x‖^2=F x from hx,mul_comm])
    rw [he]
    exact round_positive_trace_integrable hn hF hF₀ hZ ht hB hHeat
  have hh := round_gradient_multiplier_rankThree hn ht hC hd hMul hY hTan
  have he : (∫ x,F x*‖Y x‖^2 ∂μ) = ∫ x,‖d x‖^2*‖Y x‖^2 ∂μ :=
    integral_congr_ae (hdb.mono fun x hx => by change F x*‖Y x‖^2 = ‖d x‖^2*‖Y x‖^2; rw [show ‖d x‖^2=F x from hx])
  rw [he]
  exact hh

end YauGap.Endpoint
