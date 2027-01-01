module

public import Gap.Recovery.ActualRecoveryRemainderClosure
public import Gap.Recovery.ActualRecoveryRemainderTest
public import Gap.Recovery.ActualRecoveryM27CurlDual
public import Gap.Geometry.LocalJetNormRescale

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace RankOne
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

set_option maxHeartbeats 1600000 in
/-- Exact M:17 receiver on the original weak detector remainder. Three
real dual sources at the requested short time control the actual
physical remainder, not merely a projection or an independent field. -/
theorem actual_recovery_M27_remainder_receiver (hn : 0<n) (pair : SmoothPair ρ A)
    {g : Amb n→ℝ} {dg : Amb n→Amb n} (hg : Measurable g)
    (hG : VolumeHOne g dg) (hF : MemLp (fun x=>ρ x*g x) 2 (round n))
    {l B : ℝ} (hl : 0<l) (hl₁ : l≤1)
    (hB : ∀ x,‖x‖=Real.sqrt n→|ρ x*g x|≤B)
    (R : rankThreeSobolevSpace n l) (K : tensorSobolevSpace n l)
    (hR : ∀ W : RankOne.SmoothTangent n, ⟪R,rankThreeSobolevJet n l (smoothEmbed n W)⟫_ℝ=
      ∫ x,⟪A x (dg x),W.val x⟫_ℝ ∂weighted ρ)
    (hK : TensorDistributionLoad K (tensorCurvatureSource (normalChargeTensor ρ A g))) :
    let P := normalChargeTensor ρ A g
    let U := closedRecoveryPrimitive hn hl.le hF
    let Z x := roundH2Hess U x+P x-tensorRotationHeat hn l.toNNReal P x
    let F := roundWeakCurl hn (weakNormalChargeTensor hn pair hG) hl hl₁
    (∫ x,hsSq (Z x) ∂round n)≤126*(‖R‖^2+‖K‖^2+‖F‖^2) := by
  intro P U Z F
  let J : End n→L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let H := J.compLpL 2 (round n) (roundH2Hess U)
  let N := weakNormalChargeTensor hn pair hG
  let Q := tensorRotationHeat hn l.toNNReal P
  let hQ := J.comp_memLp' (normalCharge_rotation_heat_memLp hn hl pair hg (hF.integrable (by norm_num)))
  let V := hQ.toLp (fun x=>J (Q x))
  have hH : H∈smoothTensorLTwoSpace n := recovery_weak_hessian_mem_tensorSpace hn U
  have hV : V∈smoothTensorLTwoSpace n := recovery_weak_normal_heat_mem_tensorSpace hn pair hg hG hF hl
  let Z0 : smoothTensorLTwoSpace n :=
    ⟨H+N.val-V,(smoothTensorLTwoSpace n).sub_mem ((smoothTensorLTwoSpace n).add_mem hH N.property) hV⟩
  have hz : (Z0 : Lp (TensorCoordinates n) 2 (round n))=ᵐ[round n] fun x=>J (Z x) := by
    filter_upwards [Lp.coeFn_sub (H+N.val) V,Lp.coeFn_add H N.val,J.coeFn_compLpL (roundH2Hess U),
      weakNormalChargeTensor_ae hn pair hG,hQ.coeFn_toLp] with x hx hy hH' hN' hV'
    change (Z0 : Lp (TensorCoordinates n) 2 (round n)) x=_
    rw [show (Z0 : Lp (TensorCoordinates n) 2 (round n)) x=(H+N.val-V) x from rfl,hx,Pi.sub_apply,hy,Pi.add_apply]
    change H x=J (roundH2Hess U x) at hH'
    change N.val x=J (P x) at hN'
    change V x=J (Q x) at hV'
    rw [hH',hN',hV']
    change _=J (roundH2Hess U x+P x-Q x)
    rw [map_sub,map_add]
  let P3 := rankThreeDistributionPrimitive hn hl hl.le
  let P2 := tensorDistributionPrimitive hn hl hl.le
  let J₁ := rankOneNativeJet hn zero_lt_one (rankThreeRescale n hl (P3 R))
  let J₂ := (tensorRescale n hl (P2 K)).val
  let X := rankThreeRescale n hl (P3 F)
  let J₃ : rankThreeRoundH1JetClosure n :=
    ⟨X.val,(RankOne.rankThreeRoundH1JetClosure_eq n).symm ▸ X.property⟩
  let T := weakLocalCorrectedTensor hn J₁ J₂ J₃
  let T0 : smoothTensorLTwoSpace n := ⟨T,localSymProjection_mem _⟩
  have hEq : Z0=T0 := by
    apply smoothTensorLTwo_ext_inner
    intro W
    change ⟪(Z0 : Lp (TensorCoordinates n) 2 (round n)),smoothSymTangentToLp W⟫_ℝ=⟪T,smoothSymTangentToLp W⟫_ℝ
    have hZPair : ⟪(Z0 : Lp (TensorCoordinates n) 2 (round n)),smoothSymTangentToLp W⟫_ℝ=
        roundTensorPair n Z W.val := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hz,smoothSymTangentToLp_ae W] with x hx hy
      rw [hx,hy]
      rfl
    rw [hZPair]
    have hTest := recovery_closed_remainder_scalar_test hn pair hg hF hl hB W
    change roundTensorPair n Z W.val=_ at hTest
    rw [hTest,← weak_local_tensor_hessian_test hn pair hG hl W]
    exact (weakLocalCorrectedTensor_actual_source_pair hn pair hG hl hl₁ hl.le R K hR hK W).symm
  have hMass : (∫ x,hsSq (Z x) ∂round n)=‖T‖^2 := by
    rw [← show (Z0 : Lp (TensorCoordinates n) 2 (round n))=T from congrArg Subtype.val hEq,
      hilbert_Lp_normSq]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    change hsSq (Z x)=‖(Z0 : Lp (TensorCoordinates n) 2 (round n)) x‖^2
    rw [hx]
    rfl
  have hP3 : ‖P3‖≤3 := (rankThreeDistributionPrimitive_norm hn hl hl.le).trans_eq
    (by rw [div_self hl.ne']; norm_num)
  have hP2 : ‖P2‖≤3 := (tensorDistributionPrimitive_norm hn hl hl.le).trans_eq
    (by rw [div_self hl.ne']; norm_num)
  have h₁ : ‖J₁‖≤Real.sqrt 2*(3*‖R‖) := by
    unfold J₁
    exact ((rankOneNativeJet hn zero_lt_one).le_opNorm _).trans
      (mul_le_mul (rankOneNativeJet_norm hn zero_lt_one)
        ((rankThreeRescale_norm_le hl hl₁ _).trans
          ((P3.le_opNorm _).trans (mul_le_mul_of_nonneg_right hP3 (norm_nonneg _))))
        (norm_nonneg _) (Real.sqrt_nonneg _))
  have h₂ : ‖J₂‖≤3*‖K‖ := (tensorRescale_norm_le hl hl₁ _).trans
    ((P2.le_opNorm _).trans (mul_le_mul_of_nonneg_right hP2 (norm_nonneg _)))
  have h₃ : ‖J₃‖≤3*‖F‖ := (rankThreeRescale_norm_le hl hl₁ _).trans
    ((P3.le_opNorm _).trans (mul_le_mul_of_nonneg_right hP3 (norm_nonneg _)))
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_pow] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h₃ 2
  rw [hMass]
  refine (weakLocalCorrectedTensor_norm_sq hn J₁ J₂ J₃).trans ?_
  nlinarith only [h1,h2,h3,sq_nonneg ‖K‖,sq_nonneg ‖F‖]

end YauGap.Recovery
