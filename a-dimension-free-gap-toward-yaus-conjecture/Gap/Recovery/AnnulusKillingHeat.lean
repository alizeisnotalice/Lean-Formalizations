module

public import Gap.Recovery.AnnulusKillingAdjoint
public import Gap.Recovery.AnnulusFixedHilbertSemigroup
public import Gap.Recovery.VectorHeatAdjoint

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

def killingCurrent (R : Amb n → Amb n) (x : Amb n) : AnnulusBivector n :=
  sphereBivector n x (R x)

theorem killingCurrent_smooth {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (killingCurrent R) := by
  change ContDiff ℝ ∞ (fun x => bivectorBilinear n ((Real.sqrt (n:ℝ))⁻¹ • x) (R x))
  exact (((bivectorBilinear n).contDiff.comp (contDiff_id.const_smul ((Real.sqrt (n:ℝ))⁻¹))).clm_apply hR)

/-- The true normalized Killing map sends the one-form negative norm
into the fixed-bivector negative norm at uniformly bounded cost. -/
theorem killingCurrent_dual (hn : 2 ≤ n) {l D : ℝ} (hl : 0 < l) (hD : 0 ≤ D)
    {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R)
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

/-- Heat smoothing of the actual bivector source yields its physical
negative-norm estimate, with (l^{-1}+4+t^{-1}) as the elementary bound. -/
theorem fixedSpaceHeat_killingCurrent_sq (hn : 2 ≤ n) {t l D : ℝ} (ht : 0 < t) (hl : 0 < l)
    (hD : 0 ≤ D) {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R)
    (hDual : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n R Y)^2 ≤ D*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n)) :
    (∫ x, ‖fixedSpaceHeat n t (killingCurrent R) x‖^2 ∂round n) ≤ D*(l⁻¹+4+t⁻¹) := by
  let u := fixedSpaceHeat n t (killingCurrent R)
  let Z := fixedSpaceHeat n t u
  let X := ∫ x, ‖u x‖^2 ∂round n
  let hn₀ : 0 < n := by omega
  have hu : ContDiff ℝ ∞ u := fixedSpaceHeat_smooth hn₀ ht (killingCurrent_smooth hR)
  have hZ : ContDiff ℝ ∞ Z := fixedSpaceHeat_smooth hn₀ ht hu
  have hPair : (∫ x, ⟪killingCurrent R x,Z x⟫_ℝ ∂round n) = X := by
    rw [← fixedSpaceHeat_pair hn₀ ht (killingCurrent_smooth hR).continuous hu.continuous]
    change (∫ x,⟪u x,u x⟫_ℝ ∂round n) = X
    apply integral_congr_ae
    exact ae_of_all _ fun x => real_inner_self_eq_norm_sq (u x)
  have h := killingCurrent_dual hn hl hD hR hDual hZ
  rw [hPair] at h
  have hN := fixedSpaceHeat_L2_contraction hn₀ ht hu.continuous
  have hG := fixedSpaceHeat_grad_sq_le hn₀ ht hu
  have hI₁ : Integrable (fun x => (l⁻¹+4)*‖Z x‖^2) (round n) :=
    (round_integrable_of_continuous (hZ.continuous.norm.pow 2)).const_mul _
  have hI₂ : Integrable (fun x => 2*fixedSpaceGradientEnergy Z x) (round n) :=
    (round_integrable_of_continuous (fixedSpaceGradientEnergy_continuous hZ)).const_mul _
  have h₁ : (∫ x,(l⁻¹+4)*‖Z x‖^2+2*fixedSpaceGradientEnergy Z x ∂round n) ≤
      (l⁻¹+4+t⁻¹)*X := by
    rw [integral_add hI₁ hI₂,integral_const_mul,integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hN (by positivity))
      (mul_le_mul_of_nonneg_left hG (by norm_num))).trans_eq ?_
    change (l⁻¹+4)*X+2*((2*t)⁻¹*X) = _
    field_simp
  have hB := h.trans (mul_le_mul_of_nonneg_left h₁ hD)
  rw [← mul_assoc] at hB
  have hx : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
  change X ≤ _
  rcases hx.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hB) h₀

end YauGap.Recovery
