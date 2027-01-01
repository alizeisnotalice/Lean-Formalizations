module

public import Gap.Geometry.WeakLocalTensorTimeSum
public import Gap.Geometry.LocalCorrectedEnergy

/-! # The jet formula agrees with the original smooth corrected tensor -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def localCurrentJetOfSmooth {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) : LocalCurrentJetLp n :=
  (memLp_roundSupport (round_support n) (RankOne.valueJet_cont hY)).toLp (RankOne.valueJet Y)

def localCurvatureJetOfSmooth {Y : Amb n → End n} (hY : ContDiff ℝ ∞ Y) : LocalCurvatureJetLp n :=
  (memLp_roundSupport (round_support n)
    (tensorScaledCutJet_continuous 1 continuous_const hY)).toLp (tensorScaledCutJet 1 (fun _ => 1) Y)

def localCurlJetOfSmooth {Y : Amb n → RankThree n} (hY : ContDiff ℝ ∞ Y) : rankThreeRoundH1JetClosure n :=
  ⟨rankThreeFullJetLp ⟨Y,hY⟩,rankThreeRoundH1JetClosure_mem hY⟩

theorem localCurrentJetOfSmooth_pair (hn : 0 < n) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hYT : RankOne.Tangent Y) (W : SmoothSymTangentTensorFields n) :
    ⟪localCurrentDerivativeLp n (localCurrentJetOfSmooth hY),smoothSymTangentToLp W⟫_ℝ =
      -roundVectorPair n Y (divTensor W.val) := by
  let J := localCurrentJetOfSmooth hY
  rw [L2.inner_def]
  have hC : J =ᵐ[round n] RankOne.valueJet Y := MemLp.coeFn_toLp _
  have hP : (localCurrentDerivativeLp n) J =ᵐ[round n] fun x =>
      (WithLp.sndL 2 ℝ (Amb n) (TensorCoordinates n)) (J x) :=
    ContinuousLinearMap.coeFn_compLpL _ J
  have e : (∫ x, ⟪localCurrentDerivativeLp n J x,smoothSymTangentToLp W x⟫_ℝ ∂round n) =
      ∫ x, ⟪tensorCoordinates (W.val x),RankOne.derivative Y x⟫_ℝ ∂round n := by
    apply integral_congr_ae
    filter_upwards [hP,hC,smoothSymTangentToLp_ae W] with x hp hc hw
    rw [hp,hc,hw]
    exact real_inner_comm _ _
  rw [e,roundVectorPair_comm Y (divTensor W.val)]
  exact divTensor_green hn (smoothSymTangent W).1 hY hYT
    (fun x hx => (smoothSymTangent W).2.1 x hx |>.2)
    (fun x hx => (smoothSymTangent W).2.1 x hx |>.1)
    (fun x hx u v => (real_inner_comm _ _).trans ((smoothSymTangent W).2.2 x hx v u))

theorem localCurvatureJetOfSmooth_pair {Y : Amb n → End n} (hY : ContDiff ℝ ∞ Y)
    (W : SmoothSymTangentTensorFields n) :
    ⟪localCurvatureValueLp n (localCurvatureJetOfSmooth hY),smoothSymTangentToLp W⟫_ℝ =
      roundTensorPair n Y W.val := by
  let J := localCurvatureJetOfSmooth hY
  rw [L2.inner_def]
  have hJ : J =ᵐ[round n] tensorScaledCutJet 1 (fun _ => 1) Y := MemLp.coeFn_toLp _
  have hP : (localCurvatureValueLp n) J =ᵐ[round n] fun x =>
      (WithLp.fstL 2 ℝ (TensorCoordinates n) (TensorLieJet n)) (J x) :=
    ContinuousLinearMap.coeFn_compLpL _ J
  apply integral_congr_ae
  filter_upwards [hP,hJ,smoothSymTangentToLp_ae W] with x hp hj hw
  rw [hp,hj,hw]
  change ⟪(Real.sqrt (1:ℝ)⁻¹*1) • tensorCoordinates (Y x),tensorCoordinates (W.val x)⟫_ℝ = _
  simp

set_option maxHeartbeats 850000 in
theorem weak_local_corrected_tensor_smooth (hn : 0 < n)
    {ρ g : Amb n → ℝ} {A : Amb n → End n} (pair : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let P := normalChargeTensor ρ A g
    let hP := normalChargeTensor_smooth pair hg
    let hR := chargeCurrent_smooth pair hg
    let J₁ := localCurrentJetOfSmooth (localCurrentPrimitive_smooth hn ht.le hR)
    let J₂ := localCurvatureJetOfSmooth (localCurvaturePrimitive_smooth hn ht.le hP)
    let J₃ := localCurlJetOfSmooth (localCurlPrimitive_smooth hn ht.le hP)
    weakLocalCorrectedTensor hn J₁ J₂ J₃ =
      smoothSymTangentToLp ⟨localHeatCorrectedTensor hn pair hg hs ht,
        localHeatCorrectedTensor_geometry hn pair hg hs ht⟩ := by
  intro P hP hR J₁ J₂ J₃
  let Z := localHeatCorrectedTensor hn pair hg hs ht
  let Zs : SmoothSymTangentTensorFields n := ⟨Z,localHeatCorrectedTensor_geometry hn pair hg hs ht⟩
  let J := weakLocalCorrectedTensor hn J₁ J₂ J₃
  have hm : J ∈ smoothTensorLTwoSpace n := localSymProjection_mem _
  let J₀ : smoothTensorLTwoSpace n := ⟨J,hm⟩
  have hRtan : RankOne.Tangent (localCurrentPrimitive hn t (chargeGradientSource ρ A g)) :=
    localCurrentPrimitive_tangent hn t hR (fun _ hx => chargeGradientSource_tangent pair g hx)
  have hEq : J₀ = smoothTensorLTwo n Zs := by
    apply smoothTensorLTwo_ext_inner
    intro W
    change ⟪J,smoothSymTangentToLp W⟫_ℝ = ⟪smoothSymTangentToLp Zs,smoothSymTangentToLp W⟫_ℝ
    have hp := weakLocalCorrectedTensor_pair hn J₁ J₂ J₃ W
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right] at hp
    have h₁ := localCurrentJetOfSmooth_pair hn (localCurrentPrimitive_smooth hn ht.le hR) hRtan W
    have h₂ := localCurvatureJetOfSmooth_pair (localCurvaturePrimitive_smooth hn ht.le hP) W
    have h₃ := rankThreeFullJet_curlPair ⟨localCurlPrimitive hn t P,localCurlPrimitive_smooth hn ht.le hP⟩ W
    change _ = (1/2)*⟪rankThreeFullJetLp ⟨localCurlPrimitive hn t P,localCurlPrimitive_smooth hn ht.le hP⟩,curlTestJetLp W⟫_ℝ +
      ⟪localCurrentDerivativeLp n J₁,smoothSymTangentToLp W⟫_ℝ +
      ⟪localCurvatureValueLp n J₂,smoothSymTangentToLp W⟫_ℝ at hp
    change ⟪localCurrentDerivativeLp n J₁,smoothSymTangentToLp W⟫_ℝ = _ at h₁
    change ⟪localCurvatureValueLp n J₂,smoothSymTangentToLp W⟫_ℝ = _ at h₂
    rw [hp,h₁,h₂,h₃,L2.inner_def]
    have he : (∫ x,⟪smoothSymTangentToLp Zs x,smoothSymTangentToLp W x⟫_ℝ ∂round n) =
        roundTensorPair n Z W.val := by
      apply integral_congr_ae
      filter_upwards [smoothSymTangentToLp_ae Zs,smoothSymTangentToLp_ae W] with x hZ hW
      rw [hZ,hW]
    rw [he]
    rw [localHeatCorrectedTensor_primitive_pairing hn pair hg hs ht W.val
      (smoothSymTangent W).1 (smoothSymTangent W).2.1 (smoothSymTangent W).2.2]
    simp only [P,sub_eq_add_neg]
    rfl
  exact congrArg Subtype.val hEq

end YauGap.Geometry
