module

public import Gap.Angular.CentralDerivativeSource
public import Gap.Geometry.CommonCurlProductM10

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The physical single-load curl after multiplication separates the
localized original curl and the complete derivative of the multiplier. -/
theorem normalCurl_single_product (h : SmoothPair ρ A)
    {W H : Amb n → ℝ} {dW dH : Amb n → Amb n} (hW : VolumeHOne W dW) (hH : VolumeHOne H dH)
    (hG : VolumeHOne (W*H) (fun x ↦ H x • dW x+W x • dH x))
    (hHB : ∀ᵐ x ∂round n, ‖H x‖ ≤ 1) (F : SmoothRankThreeFields n) :
    (∫ x,normalTensorSobolevPair ρ (W*H) A (fun x ↦ H x • dW x+W x • dH x) F.val x ∂round n) =
      (∫ x,H x*normalTensorSobolevPair ρ W A dW F.val x ∂round n)+
      ∫ x,W x*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ ∂weighted ρ := by
  let I := normalTensorSobolevPair ρ (W*H) A (fun x ↦ H x • dW x+W x • dH x) F.val
  let J x := H x*normalTensorSobolevPair ρ W A dW F.val x
  let K x := W x*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ
  have hi := normalTensorSobolevPair_integrable h hG F
  have hj : Integrable J (round n) := (normalTensorSobolevPair_integrable h hW F).bdd_mul hH.1.aestronglyMeasurable hHB
  have hEq (x : Amb n) : I x = J x+ρ x*K x := by
    unfold I J K
    rw [normalTensorSobolevPair_coeffs,normalTensorSobolevPair_coeffs,
      inner_add_left,real_inner_smul_left,real_inner_smul_left]
    unfold normalCurlGradCoeff
    simp only [real_inner_smul_right,wedgeTestVector_pair]
    rw [real_inner_comm (F.val x) (wedgeRankThree (dH x) (complement A x))]
    dsimp only [Pi.mul_apply]
    ring
  have hk : Integrable (fun x ↦ ρ x*K x) (round n) := (hi.sub hj).congr
    (ae_of_all _ fun x ↦ by change I x-J x = ρ x*K x; rw [hEq]; ring)
  change ∫ x,I x ∂round n = (∫ x,J x ∂round n)+∫ x,K x ∂weighted ρ
  rw [weighted_integral_eq_mul h,← integral_add hj hk]
  exact integral_congr_ae (ae_of_all _ hEq)

/-- The physical weak product rule against a bounded measurable localization. -/
theorem normalCurl_single_weighted_product (h : SmoothPair ρ A)
    {W H : Amb n → ℝ} {dW dH : Amb n → Amb n} (hW : VolumeHOne W dW) (hH : VolumeHOne H dH)
    (hG : VolumeHOne (W*H) (fun x ↦ H x • dW x+W x • dH x))
    (hHB : ∀ᵐ x ∂round n, ‖H x‖ ≤ 1)
    {χ : Amb n → ℝ} (hχm : AEStronglyMeasurable χ (round n)) (hχB : ∀ᵐ x ∂round n, ‖χ x‖ ≤ 1) (F : SmoothRankThreeFields n) :
    (∫ x,χ x*normalTensorSobolevPair ρ (W*H) A (fun x ↦ H x • dW x+W x • dH x) F.val x ∂round n) =
      (∫ x,H x*(χ x*normalTensorSobolevPair ρ W A dW F.val x) ∂round n)+
      ∫ x,(W x*χ x)*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ ∂weighted ρ := by
  let I x := χ x*normalTensorSobolevPair ρ (W*H) A (fun x ↦ H x • dW x+W x • dH x) F.val x
  let J x := H x*(χ x*normalTensorSobolevPair ρ W A dW F.val x)
  let K x := (W x*χ x)*⟪wedgeRankThree (dH x) (complement A x),F.val x⟫_ℝ
  have hi := (normalTensorSobolevPair_integrable h hG F).bdd_mul hχm hχB
  have hj : Integrable J (round n) := ((normalTensorSobolevPair_integrable h hW F).bdd_mul hχm hχB).bdd_mul hH.1.aestronglyMeasurable hHB
  have hEq (x : Amb n) : I x = J x+ρ x*K x := by
    unfold I J K
    rw [normalTensorSobolevPair_coeffs,normalTensorSobolevPair_coeffs,
      inner_add_left,real_inner_smul_left,real_inner_smul_left]
    unfold normalCurlGradCoeff
    simp only [real_inner_smul_right,wedgeTestVector_pair]
    rw [real_inner_comm (F.val x) (wedgeRankThree (dH x) (complement A x))]
    dsimp only [Pi.mul_apply]
    ring
  have hk : Integrable (fun x ↦ ρ x*K x) (round n) := (hi.sub hj).congr
    (ae_of_all _ fun x ↦ by change I x-J x = ρ x*K x; rw [hEq]; ring)
  change ∫ x,I x ∂round n = (∫ x,J x ∂round n)+∫ x,K x ∂weighted ρ
  rw [weighted_integral_eq_mul h,← integral_add hj hk]
  exact integral_congr_ae (ae_of_all _ hEq)

end YauGap.Geometry
