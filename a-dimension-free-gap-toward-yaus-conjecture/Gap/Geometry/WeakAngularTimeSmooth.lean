module

public import Gap.Geometry.WeakAngularTimeForms

/-! # Agreement of the weak angular forms with the original smooth W20 identity -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint YauGap.Moving
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem mixedEnergy_vectorPair (h : SmoothPair ρ A) {G W : Amb n → ℝ} :
    mixedEnergy (weighted ρ) A G W =
      roundVectorPair n (chargeGradientSource ρ A G) (gradS W) := by
  unfold mixedEnergy roundVectorPair
  rw [weighted_integral_eq_mul h]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have hA := (h.2.2.2 x hx).2.1
  have hAg : A x (gradS G x) = A x (gradient G x) := by
    unfold gradS
    rw [proj_apply,map_sub]
    simp only [map_smul,hA.1,smul_zero,sub_zero]
  have hRad : ⟪A x (gradient G x),x⟫_ℝ = 0 := by
    rw [hA.2.1 _ _,hA.1,inner_zero_right]
  change ρ x*⟪A x (gradient G x),gradient W x⟫_ℝ =
    ⟪ρ x • A x (gradS G x),gradS W x⟫_ℝ
  rw [hAg,real_inner_smul_left,gradS,proj_apply,inner_sub_right]
  simp only [real_inner_smul_right,hRad,mul_zero,sub_zero]

def smoothAngularVolumeJet (g : Amb n → ℝ) (hg : ContDiff ℝ ∞ g) : AngularVolumeJet n :=
  ((memLp_roundSupport (round_support n) hg.continuous).toLp g,
    (memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous).toLp (gradS g))

set_option maxHeartbeats 1800000 in
theorem weakAngularTime_smooth (hn : 0 < n) (h : SmoothPair ρ A)
    {G W : Amb n → ℝ} (hG : ContDiff ℝ ∞ G) (hW : ContDiff ℝ ∞ W) {t : ℝ} (ht : 0 ≤ t) :
    let u := smoothAngularVolumeJet G hG
    let v := smoothAngularVolumeJet W hW
    weakAngularBoundary h (tensorHeatLaw n hn (Real.toNNReal t)) u v-
      weakAngularBoundary h (tensorHeatLaw n hn 0) u v =
    weakAngularTimeForm h (rotationTimeMixture hn 0 t) u v := by
  intro u v
  have hRep {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
      (smoothAngularVolumeJet g hg).1 =ᵐ[round n] g ∧
      (smoothAngularVolumeJet g hg).2 =ᵐ[round n] gradS g :=
    ⟨(memLp_roundSupport (round_support n) hg.continuous).coeFn_toLp,
      (memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous).coeFn_toLp⟩
  obtain ⟨hUs,hUd,hUt,hUr,hUc⟩ :=
    angularVolumeJet_representatives h (hRep hG).1 (hRep hG).2
  obtain ⟨hVs,hVd,hVt,hVr,hVc⟩ :=
    angularVolumeJet_representatives h (hRep hW).1 (hRep hW).2
  let fG := ρ*G
  let fW := ρ*W
  let TG := normalChargeTensor ρ A G
  let TW := normalChargeTensor ρ A W
  let RG := chargeGradientSource ρ A G
  let RW := chargeGradientSource ρ A W
  have hfG : ContDiff ℝ ∞ fG := h.1.mul hG
  have hfW : ContDiff ℝ ∞ fW := h.1.mul hW
  have hTG := normalChargeTensor_smooth h hG
  have hTW := normalChargeTensor_smooth h hW
  have hRG : Continuous RG := by
    unfold RG chargeGradientSource
    exact h.1.continuous.smul (h.2.1.continuous.clm_apply (contDiff_gradS hG).continuous)
  have hRW : Continuous RW := by
    unfold RW chargeGradientSource
    exact h.1.continuous.smul (h.2.1.continuous.clm_apply (contDiff_gradS hW).continuous)
  have hUd' : angularGradientSource h u =ᵐ[round n] gradS fG :=
    hUd.trans (ae_of_all _ fun x => angularWeakGradient_smooth h hG x)
  have hVd' : angularGradientSource h v =ᵐ[round n] gradS fW :=
    hVd.trans (ae_of_all _ fun x => angularWeakGradient_smooth h hW x)
  have hUc' : angularCurlSource h u =ᵐ[round n] roundCurlRankThree TG :=
    hUc.trans ((round_support n).mono fun x hx => angularWeakCurl_smooth hn h hG hx)
  have hVc' : angularCurlSource h v =ᵐ[round n] roundCurlRankThree TW :=
    hVc.trans ((round_support n).mono fun x hx => angularWeakCurl_smooth hn h hW hx)
  have hS (l : NNReal) : angularScalarPair (tensorHeatLaw n hn l) (angularScalarSource h u) (angularScalarSource h v) =
      ∫ x,fG x*scalarRotationHeat hn l fW x ∂round n :=
    angularScalarPair_heat hn l hfG.continuous hfW.continuous hUs hVs
  have hT (l : NNReal) : angularTensorPair (tensorHeatLaw n hn l) (angularTensorSource h u) (angularTensorSource h v) =
      roundTensorPair n TG (tensorRotationHeat hn l TW) :=
    angularTensorPair_heat hn l hTG.continuous hTW.continuous hUt hVt
  have hC (l : NNReal) : angularRankThreePair (tensorHeatLaw n hn l) (angularCurlSource h u) (angularCurlSource h v) =
      ∫ x,⟪roundCurlRankThree TG x,rankThreeRotationHeat hn l (roundCurlRankThree TW) x⟫_ℝ ∂round n :=
    angularRankThreePair_heat hn l (roundCurlRankThree_contDiff hTG).continuous
      (roundCurlRankThree_contDiff hTW).continuous hUc' hVc'
  have hR (l : NNReal) : angularVectorPair (tensorHeatLaw n hn l) (angularCurrentSource h u) (angularCurrentSource h v) =
      roundVectorPair n RG (vectorRotationHeat hn l RW) :=
    angularVectorPair_heat hn l hRG hRW hUr hVr
  have hX (l : NNReal) : angularVectorPair (tensorHeatLaw n hn l) (angularCurrentSource h u) (angularGradientSource h v) =
      mixedEnergy (weighted ρ) A G (scalarRotationHeat hn l fW) := by
    rw [angularVectorPair_heat hn l hRG (contDiff_gradS hfW).continuous hUr hVd',mixedEnergy_vectorPair h]
    congr 1
    exact (funext (gradS_rotationHeat hn l hfW)).symm
  have hY (l : NNReal) : angularVectorPair (tensorHeatLaw n hn l) (angularCurrentSource h v) (angularGradientSource h u) =
      mixedEnergy (weighted ρ) A W (scalarRotationHeat hn l fG) := by
    rw [angularVectorPair_heat hn l hRW (contDiff_gradS hfG).continuous hVr hUd',mixedEnergy_vectorPair h]
    congr 1
    exact (funext (gradS_rotationHeat hn l hfG)).symm
  rw [weakAngularTimeForm_interval hn h ht]
  unfold weakAngularBoundary weakAngularTimeForm
  simp_rw [hS,hT,hC,hR,hX,hY]
  exact mixed_angular_heat_time_identity hn h hG hW ht

end YauGap.Geometry
