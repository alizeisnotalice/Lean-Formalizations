module

public import Gap.Angular.RoughTensorGreen
public import Gap.Geometry.TensorHeatPDE

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

noncomputable def tensorCurvatureEnergy (W : Amb n → End n) (x : Amb n) : ℝ :=
  (((n : ℝ)+1) * hsSq (W x) - (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2) / n

theorem tensorCurvatureEnergy_nonneg (hn : 0 < n) {W : Amb n → End n}
    (hTan : TangentRoundTensor W) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ tensorCurvatureEnergy W x := by
  let P := proj x
  have hP : P.comp P = P := ContinuousLinearMap.ext (proj_idempotent hn hx)
  have hWP : P.comp (W x) = W x := by
    ext1 u
    change proj x (W x u) = W x u
    have he : ⟪x,W x u⟫_ℝ = 0 := (real_inner_comm _ _).trans ((hTan x hx).2 u)
    rw [proj_apply,he,zero_smul,smul_zero,sub_zero]
  have hPT : hsSq P = (n : ℝ)+1 := by
    rw [tensor_norm_sq_eq_trace P (proj_inner_swap x),hP,trace_proj hn hx]
  have hI : ⟪tensorCoordinates (W x),tensorCoordinates P⟫_ℝ =
      LinearMap.trace ℝ (Amb n) (W x).toLinearMap := by
    rw [tensor_inner_eq_trace _ _ (proj_inner_swap x),hWP]
  have hh := abs_real_inner_le_norm (tensorCoordinates (W x)) (tensorCoordinates P)
  rw [hI] at hh
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow,← hsSq,← hsSq,hPT,mul_comm] at hSq
  exact div_nonneg (sub_nonneg.mpr hSq) (by positivity)

theorem tensorCasimir_pair_round (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hTan : TangentRoundTensor W)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ) :
    roundTensorPair n W (tensorCasimirField W) =
      -(∫ x, roundTensorCovEnergy W x ∂round n) - 2 * ∫ x, tensorCurvatureEnergy W x ∂round n := by
  have hVol := isotropic_round_stress hn
  have h₁ : Integrable (fun x ↦ ⟪tensorCoordinates (W x),tensorCoordinates (roughLapTensor W x)⟫_ℝ) (round n) :=
    hVol.integrable (continuous_tensorPair hW.continuous (roughLapTensor_contDiff hW).continuous)
  have hC : Continuous (tensorCurvatureEnergy W) := by
    unfold tensorCurvatureEnergy
    have ht : Continuous (fun x ↦ LinearMap.trace ℝ (Amb n) (W x).toLinearMap) := by
      simp_rw [← Hodge.traceCLM_apply]
      exact (Hodge.traceCLM n).continuous.comp hW.continuous
    exact (((continuous_hsSq.comp hW.continuous).const_mul _).sub (ht.pow 2)).div_const _
  have h₃ : Integrable (fun x ↦ 2 * tensorCurvatureEnergy W x) (round n) :=
    hVol.integrable (hC.const_mul 2)
  have he : roundTensorPair n W (tensorCasimirField W) =
      ∫ x, ⟪tensorCoordinates (W x),tensorCoordinates (roughLapTensor W x)⟫_ℝ -
        2 * tensorCurvatureEnergy W x ∂round n := by
    unfold roundTensorPair
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [tensorCasimirField_eq_rough hn hW hTan hx (hSym x hx),map_add,inner_add_right,
      map_smul,map_sub,real_inner_smul_right,inner_sub_right,map_smul,map_smul,
      real_inner_smul_right,real_inner_smul_right,tensor_inner_eq_trace _ _ (proj_inner_swap x),
      real_inner_self_eq_norm_sq]
    have hWP : (proj x).comp (W x) = W x := by
      ext1 u
      change proj x (W x u) = W x u
      have hh : ⟪x,W x u⟫_ℝ = 0 := (real_inner_comm _ _).trans ((hTan x hx).2 u)
      rw [proj_apply,hh,zero_smul,smul_zero,sub_zero]
    rw [hWP,tensorCurvatureEnergy,hsSq]
    ring
  rw [he,integral_sub h₁ h₃,integral_const_mul,← roundTensorPair,roundTensorPair_roughLaplacian hn hW hTan]

theorem round_tensor_heatForm_le_curl_div (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hTan : TangentRoundTensor W)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ) :
    -roundTensorPair n W (tensorCasimirField W) ≤
      2 * ((∫ x, roundTensorHalfCurlSq W x ∂round n) + (∫ x, ‖divTensor W x‖^2 ∂round n)) := by
  rw [tensorCasimir_pair_round hn hW hTan hSym]
  have hB := round_tensor_curl_div_bochner hn hW hTan (fun x hx u v ↦
    (real_inner_comm _ _).trans (hSym x hx v u))
  have hN : 0 ≤ ∫ x, roundTensorCovEnergy W x ∂round n :=
    integral_nonneg (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have hCurv : (∫ x, tensorCurvatureEnergy W x ∂round n) =
      (((n : ℝ)+1)/n) * (∫ x, hsSq (W x) ∂round n) -
      (n : ℝ)⁻¹ * ∫ x, (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2 ∂round n := by
    have hVol := isotropic_round_stress hn
    have hWi : Integrable (fun x ↦ hsSq (W x)) (round n) := hVol.integrable (continuous_hsSq.comp hW.continuous)
    have hTr : Integrable (fun x ↦ (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2) (round n) := by
      simp_rw [← Hodge.traceCLM_apply]
      exact hVol.integrable (((Hodge.traceCLM n).continuous.comp hW.continuous).pow 2)
    unfold tensorCurvatureEnergy
    simp only [div_eq_mul_inv,sub_mul]
    have hL : Integrable (fun x ↦ ((n : ℝ)+1)*hsSq (W x)*(n : ℝ)⁻¹) (round n) :=
      (hWi.const_mul _).mul_const _
    have hR : Integrable (fun x ↦ (LinearMap.trace ℝ (Amb n) (W x).toLinearMap)^2*(n : ℝ)⁻¹) (round n) :=
      hTr.mul_const _
    rw [integral_sub hL hR,integral_mul_const,integral_mul_const,integral_const_mul]
    ring
  linarith only [hB,hN,hCurv]

end YauGap.Geometry
