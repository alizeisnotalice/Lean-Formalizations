module

public import Gap.Angular.MixedAngularHeatRate
public import Gap.Angular.LocalScalarTimePairing
public import Gap.Angular.LocalCurlHeatPair

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

noncomputable def mixedChargeAngularAt (hn : 0 < n) (t : NNReal)
    (ρ : Amb n → ℝ) (A : Amb n → End n) (G W : Amb n → ℝ) : ℝ :=
  (∫ x,(ρ*G) x*scalarRotationHeat hn t (ρ*W) x ∂round n) -
    roundTensorPair n (normalChargeTensor ρ A G) (tensorRotationHeat hn t (normalChargeTensor ρ A W))

theorem mixedChargeAngularAt_diag (hn : 0 < n) (t : NNReal)
    (ρ : Amb n → ℝ) (A : Amb n → End n) (G : Amb n → ℝ) :
    mixedChargeAngularAt hn t ρ A G G = chargeAngularAt hn t ρ A G := rfl

/-- Integrated (W:20) with the real rotation heat on both ranks, including
the genuine rank-three curl. -/
theorem mixed_angular_heat_time_identity (hn : 0 < n) (h : SmoothPair ρ A)
    {G W : Amb n → ℝ} (hG : ContDiff ℝ ∞ G) (hW : ContDiff ℝ ∞ W)
    {t : ℝ} (ht : 0 ≤ t) :
    let fG := ρ*G
    let fW := ρ*W
    let P r := scalarRotationHeat hn (Real.toNNReal r)
    let Q r := tensorRotationHeat hn (Real.toNNReal r)
    let sG := normalChargeTensor ρ A G
    let sW := normalChargeTensor ρ A W
    let RG := chargeGradientSource ρ A G
    let RW := chargeGradientSource ρ A W
    mixedChargeAngularAt hn (Real.toNNReal t) ρ A G W - mixedChargeAngularAt hn 0 ρ A G W =
      ∫ r in 0..t,
        (1/2 : ℝ)*(∫ x, ⟪roundCurlRankThree sG x,
          rankThreeRotationHeat hn (Real.toNNReal r) (roundCurlRankThree sW) x⟫_ℝ ∂round n) +
        roundVectorPair n RG (vectorRotationHeat hn (Real.toNNReal r) RW) -
        mixedEnergy (weighted ρ) A G (P r fW) - mixedEnergy (weighted ρ) A W (P r fG) +
        (((n : ℝ)+1)/n)*(roundTensorPair n sG (Q r sW)-(∫ x,fG x*P r fW x ∂round n)/((n : ℝ)+1)) := by
  let fG := ρ*G
  let fW := ρ*W
  let P r := scalarRotationHeat hn (Real.toNNReal r)
  let Q r := tensorRotationHeat hn (Real.toNNReal r)
  let sG := normalChargeTensor ρ A G
  let sW := normalChargeTensor ρ A W
  let RG := chargeGradientSource ρ A G
  let RW := chargeGradientSource ρ A W
  have hfG : ContDiff ℝ ∞ fG := h.1.mul hG
  have hfW : ContDiff ℝ ∞ fW := h.1.mul hW
  have hsG : ContDiff ℝ ∞ sG := normalChargeTensor_smooth h hG
  have hsW : ContDiff ℝ ∞ sW := normalChargeTensor_smooth h hW
  have hTW : TangentRoundTensor sW := fun _ hx ↦ normalChargeTensor_tangent hn h W hx
  have hSW (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
      ⟪u,sW x v⟫_ℝ = ⟪v,sW x u⟫_ℝ :=
    normalChargeTensor_symmetric h W hx u v
  let μ := round n
  let scalarD r := ∫ x, fG x*lapS (P r fW) x ∂μ
  let tensorD r := roundTensorPair n sG (tensorCasimirField (Q r sW))
  let L : ℝ × Amb n → ℝ := fun p ↦ lapS (P p.1 fW) p.2
  let C : ℝ × Amb n → End n := fun p ↦ tensorCasimirField (Q p.1 sW) p.2
  let Ls : Amb n × ℝ → ℝ := L ∘ Prod.swap
  let Cs : Amb n × ℝ → End n := C ∘ Prod.swap
  let Js (p : Amb n × ℝ) := fG p.1
  let Jt (p : Amb n × ℝ) := tensorCoordinates (sG p.1)
  let φ (p : Amb n × ℝ) := Js p*Ls p
  let ψ (p : Amb n × ℝ) := ⟪Jt p,tensorCoordinates (Cs p)⟫_ℝ
  have hswap := (continuous_swap : Continuous (Prod.swap : Amb n × ℝ → ℝ × Amb n))
  have hL : Continuous L := local_scalarHeat_joint_laplacian hn hfW
  have hC : Continuous C := tensorCasimirField_joint_continuous hn hsW
  have hCoord : Continuous (tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hJs : Continuous Js := hfG.continuous.comp continuous_fst
  have hJt : Continuous Jt := hCoord.comp (hsG.continuous.comp continuous_fst)
  have hφ : Continuous φ := hJs.mul (hL.comp hswap)
  have hψ : Continuous ψ := hJt.inner (hCoord.comp (hC.comp hswap))
  have hInt₀ : IntervalIntegrable scalarD volume 0 t := jointIntervalIntegrable_round_time ht hφ
  have hInt₁ : IntervalIntegrable tensorD volume 0 t := jointIntervalIntegrable_round_time ht hψ
  have hS := scalar_rotation_heat_linearFTC hn hfW hfG.continuous ht
  have hT := round_tensor_heat_linearFTC hn hsW hsG.continuous hTW hSW ht
  have hZ₀ : P 0 fW = fW := by
    funext x
    simp [P,scalarRotationHeat,tensorHeatLaw_zero,integral_dirac]
  have hZ₁ : Q 0 sW = sW := by simp [Q]
  have hCombo : mixedChargeAngularAt hn (Real.toNNReal t) ρ A G W-mixedChargeAngularAt hn 0 ρ A G W =
      (∫ r in 0..t, scalarD r)-(∫ r in 0..t, tensorD r) := by
    change ((∫ x,fG x*P t fW x ∂μ)-roundTensorPair n sG (Q t sW)) -
      ((∫ x,fG x*scalarRotationHeat hn 0 fW x ∂μ)-roundTensorPair n sG (tensorRotationHeat hn 0 sW)) = _
    have hZ₀' : scalarRotationHeat hn 0 fW = fW := by simpa only [P,Real.toNNReal_zero] using hZ₀
    have hZ₁' : tensorRotationHeat hn 0 sW = sW := by simpa only [Q,Real.toNNReal_zero] using hZ₁
    rw [hZ₀',hZ₁']
    change (∫ x,fG x*P t fW x ∂μ)-(∫ x,fG x*fW x ∂μ) = _ at hS
    change roundTensorPair n sG (Q t sW)-roundTensorPair n sG sW = _ at hT
    change _ = (∫ r in 0..t, ∫ x,fG x*lapS (P r fW) x ∂μ) -
      (∫ r in 0..t, roundTensorPair n sG (tensorCasimirField (Q r sW)))
    linarith only [hS,hT]
  rw [hCombo,← intervalIntegral.integral_sub hInt₀ hInt₁]
  apply intervalIntegral.integral_congr
  intro r _
  change scalarD r-tensorD r =
    (1/2 : ℝ)*(∫ x, ⟪roundCurlRankThree sG x,
      rankThreeRotationHeat hn (Real.toNNReal r) (roundCurlRankThree sW) x⟫_ℝ ∂μ) +
      roundVectorPair n RG (vectorRotationHeat hn (Real.toNNReal r) RW) -
      mixedEnergy (weighted ρ) A G (P r fW) - mixedEnergy (weighted ρ) A W (P r fG) +
      (((n : ℝ)+1)/n)*(roundTensorPair n sG (Q r sW)-(∫ x,fG x*P r fW x ∂μ)/((n : ℝ)+1))
  have hRate := mixed_angular_heat_rate hn h (Real.toNNReal r) hG hW
  change scalarD r-tensorD r =
    (∫ x,halfCurlPair sG (Q r sW) x ∂μ) +
      roundVectorPair n RG (vectorRotationHeat hn (Real.toNNReal r) RW) -
      mixedEnergy (weighted ρ) A G (P r fW) - mixedEnergy (weighted ρ) A W (P r fG) +
      (((n : ℝ)+1)/n)*(roundTensorPair n sG (Q r sW)-(∫ x,fG x*P r fW x ∂μ)/((n : ℝ)+1)) at hRate
  simp_rw [show ∀ x, halfCurlPair sG (Q r sW) x =
    (1/2 : ℝ)*⟪roundCurlRankThree sG x,
      rankThreeRotationHeat hn (Real.toNNReal r) (roundCurlRankThree sW) x⟫_ℝ from
    halfCurlPair_heat hn (Real.toNNReal r) hsW,integral_const_mul] at hRate
  exact hRate

end YauGap.Geometry
