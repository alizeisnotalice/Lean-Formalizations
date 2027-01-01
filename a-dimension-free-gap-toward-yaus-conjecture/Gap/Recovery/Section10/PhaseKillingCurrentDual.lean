module
public import Gap.Recovery.AnnulusKillingHeat

public import Gap.Recovery.AnnulusKillingAdjoint
public import Gap.Recovery.AnnulusFixedHilbertSemigroup
public import Gap.Recovery.VectorHeatAdjoint

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

theorem phase_killingCurrent_dual_weak (hn : 2 ≤ n) {l D : ℝ} (hl : 0 < l) (hD : 0 ≤ D)
    {R : Amb n → Amb n}
    (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n R Y)^2 ≤ D*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    {Z : Amb n → AnnulusBivector n} (hZ : ContDiff ℝ ∞ Z) :
    (∫ x, ⟪killingCurrent R x,Z x⟫_ℝ ∂round n)^2 ≤
      D*(∫ x,(l⁻¹+4)*‖Z x‖^2+2*fixedSpaceGradientEnergy Z x ∂round n) := by
  let Y := fun x => normalizedKillingAdjoint n x (Z x)
  have hY : ContDiff ℝ ∞ Y := (normalizedKillingAdjoint n).contDiff.clm_apply hZ
  have hYTan (x : Amb n) (_hx : ‖x‖ = Real.sqrt n) : ⟪Y x,x⟫_ℝ = 0 :=
    normalizedKillingAdjoint_tangent x (Z x)
  have hPair : (∫ x, ⟪killingCurrent R x,Z x⟫_ℝ ∂round n) = roundVectorPair n R Y := by
    unfold roundVectorPair
    apply integral_congr_ae
    exact ae_of_all _ fun x => (normalizedKillingAdjoint_pair x (R x) (Z x)).symm
  rw [hPair]
  refine (hDual Y hY hYTan).trans (mul_le_mul_of_nonneg_left ?_ hD)
  have hI₁ : Integrable (fun x => l⁻¹*‖Y x‖^2+hsSq (covD Y x)) (round n) := by
    apply round_integrable_of_continuous
    exact ((hY.continuous.norm.pow 2).const_mul l⁻¹).add
      (continuous_hsSq.comp (contDiff_covD hY).continuous)
  have hI₂ : Integrable (fun x => (l⁻¹+4)*‖Z x‖^2+2*fixedSpaceGradientEnergy Z x) (round n) :=
    round_integrable_of_continuous (((hZ.continuous.norm.pow 2).const_mul (l⁻¹+4)).add
    ((fixedSpaceGradientEnergy_continuous hZ).const_mul 2))
  apply integral_mono_ae hI₁ hI₂
  filter_upwards [round_support n] with x hx
  have hN := pow_le_pow_left₀ (norm_nonneg _)
    (normalizedKillingAdjoint_canonical_norm (by omega : 0 < n) hx (Z x)) 2
  have hG := normalizedKillingAdjoint_covD_sq hn hZ hx
  change l⁻¹*‖Y x‖^2+hsSq (covD Y x) ≤ _
  refine (add_le_add (mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hl.le)) hG).trans_eq ?_
  ring

end YauGap.Recovery
