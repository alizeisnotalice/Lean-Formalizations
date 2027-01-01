module

public import Gap.Angular.LocalChargeHeatSources

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem mixed_angular_heat_rate (hn : 0 < n) (h : SmoothPair ρ A) (t : NNReal)
    {G W : Amb n → ℝ} (hG : ContDiff ℝ ∞ G) (hW : ContDiff ℝ ∞ W) :
    let fG := ρ*G
    let fW := ρ*W
    let HfG := scalarRotationHeat hn t fG
    let HfW := scalarRotationHeat hn t fW
    let stressG := normalChargeTensor ρ A G
    let stressW := normalChargeTensor ρ A W
    let T := tensorRotationHeat hn t stressW
    let RG := chargeGradientSource ρ A G
    let RW := chargeGradientSource ρ A W
    (∫ x, fG x*lapS HfW x ∂round n)-roundTensorPair n stressG (tensorCasimirField T) =
      (∫ x, halfCurlPair stressG T x ∂round n) +
      roundVectorPair n RG (vectorRotationHeat hn t RW) -
      mixedEnergy (weighted ρ) A G HfW - mixedEnergy (weighted ρ) A W HfG +
      (((n : ℝ)+1)/n)*(roundTensorPair n stressG T-(∫ x,fG x*HfW x ∂round n)/((n : ℝ)+1)) := by
  let μ := round n
  let fG := ρ*G
  let fW := ρ*W
  let HfG := scalarRotationHeat hn t fG
  let HfW := scalarRotationHeat hn t fW
  let Tv := normalChargeTensor ρ A G
  let Tw := normalChargeTensor ρ A W
  let T := tensorRotationHeat hn t Tw
  let RG := chargeGradientSource ρ A G
  let RW := chargeGradientSource ρ A W
  let QR := vectorRotationHeat hn t RW
  have hfG : ContDiff ℝ ∞ fG := h.1.mul hG
  have hfW : ContDiff ℝ ∞ fW := h.1.mul hW
  have hHG : ContDiff ℝ ∞ HfG := scalarRotationHeat_contDiff hn t hfG
  have hHW : ContDiff ℝ ∞ HfW := scalarRotationHeat_contDiff hn t hfW
  have hTv : ContDiff ℝ ∞ Tv := normalChargeTensor_smooth h hG
  have hTw : ContDiff ℝ ∞ Tw := normalChargeTensor_smooth h hW
  have hT : ContDiff ℝ ∞ T := tensorRotationHeat_contDiff hn t hTw
  have hTG : TangentRoundTensor Tv := fun _ hx ↦ normalChargeTensor_tangent hn h G hx
  have hTW : TangentRoundTensor Tw := fun _ hx ↦ normalChargeTensor_tangent hn h W hx
  have hSTv : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,Tv x v⟫_ℝ = ⟪v,Tv x u⟫_ℝ :=
    fun _ hx ↦ normalChargeTensor_symmetric h G hx
  have hSTw : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,Tw x v⟫_ℝ = ⟪v,Tw x u⟫_ℝ :=
    fun _ hx ↦ normalChargeTensor_symmetric h W hx
  have hTanT : TangentRoundTensor T := tensorRotationHeat_tangent hn t hTw.continuous hTW hSTw
  have hST : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,T x v⟫_ℝ = ⟪v,T x u⟫_ℝ :=
    fun _ hx ↦ tensorRotationHeat_symmetric hn t hTw.continuous hx hSTw
  have hCas := round_tensor_casimir_bilinear hn hTv hT hTG hTanT hSTv hST
  let hVol := isotropic_round_stress hn
  have hRG : ContDiff ℝ ∞ RG := chargeCurrent_smooth h hG
  have hRW : ContDiff ℝ ∞ RW := chargeCurrent_smooth h hW
  have hQR : Continuous QR := vectorRotationHeat_continuous hn t hRW.continuous
  have hCurv : (∫ x, curvatureTensorPair Tv T x ∂μ) =
      (((n : ℝ)+1)/n)*(roundTensorPair n Tv T-(∫ x,fG x*HfW x ∂μ)/((n : ℝ)+1)) := by
    have hM : Integrable (fun x ↦ ⟪tensorCoordinates (Tv x),tensorCoordinates (T x)⟫_ℝ) μ :=
      hVol.integrable (continuous_tensorPair hTv.continuous hT.continuous)
    have hP : Integrable (fun x ↦ fG x*HfW x) μ := hVol.integrable (hfG.continuous.mul hHW.continuous)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hm : ((n : ℝ)+1) ≠ 0 := by positivity
    have he : (∫ x,curvatureTensorPair Tv T x ∂μ) =
        (((n : ℝ)+1)/n)*(∫ x,⟪tensorCoordinates (Tv x),tensorCoordinates (T x)⟫_ℝ ∂μ) -
          (1/n)*(∫ x,fG x*HfW x ∂μ) := by
      rw [← integral_const_mul,← integral_const_mul,← integral_sub (hM.const_mul _) (hP.const_mul _)]
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      unfold curvatureTensorPair
      rw [normalChargeTensor_trace hn h G hx,normalChargeHeat_trace hn h t hW hx]
      change (((n : ℝ)+1)*_ - fG x*HfW x)/n = _
      ring
    refine he.trans ?_
    change _ = (((n : ℝ)+1)/n)*((∫ x,⟪tensorCoordinates (Tv x),tensorCoordinates (T x)⟫_ℝ ∂μ) -
      (∫ x,fG x*HfW x ∂μ)/((n : ℝ)+1))
    field_simp [hn',hm]
  have hScalar : (∫ x,fG x*lapS HfW x ∂μ) = - (∫ x,⟪gradS fG x,gradS HfW x⟫_ℝ ∂μ) := by
    have h := round_green hn hHW hfG
    have hs : (∫ x,⟪gradS fG x,gradS HfW x⟫_ℝ ∂μ) = ∫ x,⟪gradS HfW x,gradS fG x⟫_ℝ ∂μ :=
      integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)
    rw [hs,h,neg_neg]
  let d₁ (x : Amb n) := ⟪gradS fG x,gradS HfW x⟫_ℝ
  let d₂ (x : Amb n) := ⟪RG x,gradS HfW x⟫_ℝ
  let d₃ (x : Amb n) := ⟪gradS fG x,QR x⟫_ℝ
  let d₄ (x : Amb n) := ⟪RG x,QR x⟫_ℝ
  have h₁ : Integrable d₁ μ :=
    hVol.integrable ((contDiff_gradS hfG).continuous.inner (contDiff_gradS hHW).continuous)
  have h₂ : Integrable d₂ μ := hVol.integrable (hRG.continuous.inner (contDiff_gradS hHW).continuous)
  have h₃ : Integrable d₃ μ := hVol.integrable ((contDiff_gradS hfG).continuous.inner hQR)
  have h₄ : Integrable d₄ μ := hVol.integrable (hRG.continuous.inner hQR)
  have hDiv : (∫ x, ⟪divTensor Tv x,divTensor T x⟫_ℝ ∂μ) =
      (∫ x,d₁ x ∂μ)-(∫ x,d₂ x ∂μ)-(∫ x,d₃ x ∂μ)+(∫ x,d₄ x ∂μ) := by
    rw [← integral_sub h₁ h₂]
    change _ = (∫ x,(d₁-d₂) x ∂μ)-(∫ x,d₃ x ∂μ)+(∫ x,d₄ x ∂μ)
    rw [← integral_sub (h₁.sub h₂) h₃]
    change _ = (∫ x,(d₁-d₂-d₃) x ∂μ)+(∫ x,d₄ x ∂μ)
    rw [← integral_add ((h₁.sub h₂).sub h₃) h₄]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change ⟪divTensor Tv x,divTensor T x⟫_ℝ = d₁ x-d₂ x-d₃ x+d₄ x
    rw [normalChargeTensor_div hn h hG hx,divTensor_normalChargeHeat hn h t hW hx]
    simp only [inner_sub_left,inner_sub_right,d₁,d₂,d₃,d₄,fG,HfW,RG,QR,RW]
    ring
  have hMixG : (∫ x,d₂ x ∂μ) = mixedEnergy (weighted ρ) A G HfW :=
    chargeGradientSource_pairing hn h hG hHW
  have hMixW : (∫ x,d₃ x ∂μ) = mixedEnergy (weighted ρ) A W HfG := by
    change roundVectorPair n (gradS fG) QR = _
    rw [roundVectorPair_heat_selfAdjoint hn t (contDiff_gradS hfG).continuous hRW.continuous,
      ← funext (gradS_rotationHeat hn t hfG),roundVectorPair_comm]
    exact chargeGradientSource_pairing hn h hW hHG
  change (∫ x,fG x*lapS HfW x ∂μ)-roundTensorPair n Tv (tensorCasimirField T) =
    (∫ x,halfCurlPair Tv T x ∂μ)+(∫ x,d₄ x ∂μ)-
      mixedEnergy (weighted ρ) A G HfW - mixedEnergy (weighted ρ) A W HfG + _
  change (∫ x,fG x*lapS HfW x ∂μ) = -(∫ x,d₁ x ∂μ) at hScalar
  rw [hScalar]
  rw [hDiv,hCurv,hMixG,hMixW] at hCas
  linarith only [hCas]

end YauGap.Geometry
