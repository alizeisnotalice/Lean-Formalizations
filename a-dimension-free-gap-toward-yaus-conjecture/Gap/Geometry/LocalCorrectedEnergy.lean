module

public import Gap.Geometry.LocalCorrectedPrimitives

/-! # Physical (L²) estimate before and after local time summation -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Transfer
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem localHeatCorrectedTensor_geometry (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let Z := localHeatCorrectedTensor hn h hg hs ht
    ContDiff ℝ ∞ Z ∧ TangentRoundTensor Z ∧
      (∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,Z x v⟫_ℝ = ⟪v,Z x u⟫_ℝ) := by
  let U := primitiveAt hn (h.1.mul hg) hs ht
  let P := normalChargeTensor ρ A g
  let Q := tensorRotationHeat hn t.toNNReal P
  have hU : ContDiff ℝ ∞ U := smooth_primitiveAt hn (h.1.mul hg) hs ht
  have hP : ContDiff ℝ ∞ P := normalChargeTensor_smooth h hg
  have hPT : TangentRoundTensor P := fun _ hx => normalChargeTensor_tangent hn h g hx
  have hPS (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
      ⟪u,P x v⟫_ℝ = ⟪v,P x u⟫_ℝ := normalChargeTensor_symmetric h g hx u v
  have hQT : TangentRoundTensor Q := tensorRotationHeat_tangent hn _ hP.continuous hPT hPS
  have hQS (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
      ⟪u,Q x v⟫_ℝ = ⟪v,Q x u⟫_ℝ := tensorRotationHeat_symmetric hn _ hP.continuous hx hPS u v
  have hHZ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : hessS U x x = 0 := by
    change proj x (fderiv ℝ (gradS U) x (proj x x)) = 0
    rw [proj_position_zero hn hx,map_zero,map_zero]
  have hHT (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u : Amb n) : ⟪hessS U x u,x⟫_ℝ = 0 :=
    proj_tangent hn hx _
  refine ⟨(((contDiff_covD (contDiff_gradS hU)).const_smul s).add hP).sub
    (tensorRotationHeat_contDiff hn _ hP),?_,?_⟩
  · intro x hx
    refine ⟨?_,?_⟩
    · change s • hessS U x x + P x x-Q x x = 0
      rw [hHZ x hx,(hPT x hx).1,(hQT x hx).1,smul_zero,add_zero,sub_zero]
    · intro u
      change ⟪s • hessS U x u + P x u-Q x u,x⟫_ℝ = 0
      simp only [inner_sub_left,inner_add_left,real_inner_smul_left,hHT x hx,
        (hPT x hx).2 u,(hQT x hx).2 u,mul_zero,add_zero,sub_zero]
  · intro x hx u v
    change ⟪u,s • hessS U x v + P x v-Q x v⟫_ℝ = ⟪v,s • hessS U x u + P x u-Q x u⟫_ℝ
    have hH : ⟪u,hessS U x v⟫_ℝ = ⟪v,hessS U x u⟫_ℝ :=
      (real_inner_comm _ _).trans (hessS_symmetric hn hx hU v u)
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right,hH,hPS x hx u v,hQS x hx u v]

theorem chargeGradientSource_tangent (h : SmoothPair ρ A) (g : Amb n → ℝ) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) : ⟪chargeGradientSource ρ A g x,x⟫_ℝ = 0 := by
  have hA := (h.2.2.2 x hx).2.1
  unfold chargeGradientSource
  rw [real_inner_smul_left,hA.2.1,hA.1,inner_zero_right,mul_zero]

def localSourceEnergy (F : Amb n → RankThree n) (R : Amb n → Amb n) (K : Amb n → End n) : ℝ :=
  (∫ x, ‖F x‖^2 ∂round n) + (∫ x, rankThreeLieEnergy F x ∂round n) +
    (∫ x, hsSq (covD R x) ∂round n) + (∫ x, hsSq (K x) ∂round n)

theorem localHeatCorrectedTensor_mass (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let P := normalChargeTensor ρ A g
    let R := chargeGradientSource ρ A g
    (∫ x, hsSq (localHeatCorrectedTensor hn h hg hs ht x) ∂round n) ≤
      4*localSourceEnergy (localCurlPrimitive hn t P) (localCurrentPrimitive hn t R)
        (localCurvaturePrimitive hn t P) := by
  dsimp only
  have hP := normalChargeTensor_smooth h hg
  have hR := chargeCurrent_smooth h hg
  obtain ⟨hZ,hT,hS⟩ := localHeatCorrectedTensor_geometry hn h hg hs ht
  have hp := localHeatCorrectedTensor_primitive_pairing hn h hg hs ht
  exact localTensorPairedSources_mass hn hZ (localCurlPrimitive_smooth hn ht.le hP)
    (localCurrentPrimitive_smooth hn ht.le hR) (localCurvaturePrimitive_smooth hn ht.le hP).continuous
      hT hS (localCurrentPrimitive_tangent hn t hR (fun _ hx => chargeGradientSource_tangent h g hx)) hp

end YauGap.Geometry
