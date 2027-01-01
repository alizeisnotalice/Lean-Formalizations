module

public import Gap.Geometry.RankThreeA14
public import Gap.Angular.TensorHeatForm
public import Gap.Angular.TensorHeatJointEnergy

/-! # Forward curl energy and a genuine integrated volume bound -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

theorem round_curl_div_le_tensor_heatForm (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hT : TangentRoundTensor W)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ) :
    (∫ x, roundTensorHalfCurlSq W x ∂round n) + (∫ x, ‖divTensor W x‖^2 ∂round n) ≤
      -roundTensorPair n W (tensorCasimirField W) := by
  rw [tensorCasimir_pair_round hn hW hT hSym]
  have hB := round_tensor_curl_div_bochner hn hW hT (fun x hx u v =>
    (real_inner_comm _ _).trans (hSym x hx v u))
  have hCurv : (∫ x, tensorCurvatureEnergy W x ∂round n) =
      (((n : ℝ)+1)/n) * (∫ x, hsSq (W x) ∂round n) -
      (n : ℝ)⁻¹ * ∫ x, (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2 ∂round n := by
    have hVol := isotropic_round_stress hn
    have hWi : Integrable (fun x => hsSq (W x)) (round n) :=
      hVol.integrable (continuous_hsSq.comp hW.continuous)
    have hTr : Integrable (fun x => (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2) (round n) := by
      simp_rw [← Hodge.traceCLM_apply]
      exact hVol.integrable (((Hodge.traceCLM n).continuous.comp hW.continuous).pow 2)
    unfold tensorCurvatureEnergy
    simp only [div_eq_mul_inv,sub_mul]
    have hL : Integrable (fun x => ((n : ℝ)+1)*hsSq (W x)*(n : ℝ)⁻¹) (round n) :=
      (hWi.const_mul _).mul_const _
    have hR : Integrable (fun x => (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2*(n : ℝ)⁻¹) (round n) :=
      hTr.mul_const _
    rw [integral_sub hL hR,integral_mul_const,integral_mul_const,integral_const_mul]
    ring
  have hN : 0 ≤ ∫ x, tensorCurvatureEnergy W x ∂round n :=
    integral_nonneg_of_ae ((round_support n).mono fun _ hx => tensorCurvatureEnergy_nonneg hn hT hx)
  linarith only [hB,hN,hCurv]

set_option maxHeartbeats 550000 in
theorem round_tensor_curl_heat_integrated_upper (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hT : TangentRoundTensor W)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    let C := roundCurlRankThree W
    (∫ r in 0..t, ∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal r) C x‖^2 ∂round n) ≤
      ∫ x, hsSq (W x) ∂round n := by
  let Q := fun r : ℝ => tensorRotationHeat hn (Real.toNNReal r) W
  let F := fun r : ℝ => ∫ x, roundTensorHalfCurlSq (Q r) x ∂round n
  let G := fun r : ℝ => roundTensorPair n (Q r) (tensorCasimirField (Q r))
  have hP (r : ℝ) : F r ≤ -G r := by
    have hV := tensorRotationHeat_contDiff hn (Real.toNNReal r) hW
    have hS := tensorRotationHeat_tangent hn (Real.toNNReal r) hW.continuous hT hSym
    have hSy (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :=
      tensorRotationHeat_symmetric hn (Real.toNNReal r) hW.continuous hx hSym
    have h := round_curl_div_le_tensor_heatForm hn hV hS hSy
    have hN : 0 ≤ ∫ x, ‖divTensor (Q r) x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
    change F r+_ ≤ -G r at h
    linarith only [h,hN]
  have hF : IntervalIntegrable F volume 0 t :=
    jointIntervalIntegrable_round_time ht ((tensorRotationHeat_halfCurl_joint_continuous hn hW).comp continuous_swap)
  have hG : IntervalIntegrable G volume 0 t :=
    jointIntervalIntegrable_round_time ht (continuous_tensorHeatCasimirPair hn hW)
  have h := intervalIntegral.integral_mono_on ht hF hG.neg (fun r _ => hP r)
  change (∫ r in 0..t, F r) ≤ ∫ r in 0..t, -G r at h
  rw [intervalIntegral.integral_neg] at h
  have hId := tensorHeat_pair_time_identity hn hW hT hSym ht
  change (∫ x, hsSq (Q t x) ∂round n)-(∫ x, hsSq (W x) ∂round n) = 2*(∫ r in 0..t, G r) at hId
  have hQ : 0 ≤ ∫ x, hsSq (Q t x) ∂round n := integral_nonneg fun _ => sq_nonneg _
  dsimp only
  simp_rw [← roundCurlRankThree_rotationHeat hn _ hW,roundCurlRankThree_normSq,integral_const_mul,
    intervalIntegral.integral_const_mul]
  change 2*(∫ r in 0..t, F r) ≤ ∫ x, hsSq (W x) ∂round n
  linarith only [h,hId,hQ]

end YauGap.Geometry
