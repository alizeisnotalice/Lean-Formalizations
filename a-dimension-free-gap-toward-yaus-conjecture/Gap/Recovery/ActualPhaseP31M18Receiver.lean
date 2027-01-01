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
/-- The actual physical M18 remainder is bounded by the chosen tensor estimate; the physical field lies in the true symmetric tangent completion, and the projection of the chosen tested tensor onto that space equals it. -/
theorem actual_recovery_M18_remainder_receiver (hn : 0<n) (pair : SmoothPair ρ A)
    {g : Amb n→ℝ} {dg : Amb n→Amb n} (hg : Measurable g)
    (hG : VolumeHOne g dg) (hF : MemLp (fun x=>ρ x*g x) 2 (round n))
    {l B : ℝ} (hl : 0<l) (hl₁ : l≤1)
    (hB : ∀ x,‖x‖=Real.sqrt n→|ρ x*g x|≤B)
    (T : Lp (TensorCoordinates n) 2 (round n))
    (hT : ∀ W : SmoothSymTangentTensorFields n, ⟪T,smoothSymTangentToLp W⟫_ℝ =
      ∫ x,(ρ x*g x)*localTensorScalarTest hn l A W x ∂round n) :
    let P := normalChargeTensor ρ A g
    let U := closedRecoveryPrimitive hn hl.le hF
    let Z x := roundH2Hess U x+P x-tensorRotationHeat hn l.toNNReal P x
    (∫ x,hsSq (Z x) ∂round n)≤‖T‖^2 := by
  intro P U Z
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
  let T0 : smoothTensorLTwoSpace n := ⟨localSymProjection n T,localSymProjection_mem _⟩
  have hEq : Z0=T0 := by
    apply smoothTensorLTwo_ext_inner
    intro W
    change ⟪(Z0 : Lp (TensorCoordinates n) 2 (round n)),smoothSymTangentToLp W⟫_ℝ=⟪localSymProjection n T,smoothSymTangentToLp W⟫_ℝ
    have hZPair : ⟪(Z0 : Lp (TensorCoordinates n) 2 (round n)),smoothSymTangentToLp W⟫_ℝ=
        roundTensorPair n Z W.val := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hz,smoothSymTangentToLp_ae W] with x hx hy
      rw [hx,hy]
      rfl
    rw [hZPair,localSymProjection_pair,hT]
    have hTest := recovery_closed_remainder_scalar_test hn pair hg hF hl hB W
    change roundTensorPair n Z W.val=_ at hTest
    exact hTest
  have hMass : (∫ x,hsSq (Z x) ∂round n)=‖localSymProjection n T‖^2 := by
    rw [← show (Z0 : Lp (TensorCoordinates n) 2 (round n))=localSymProjection n T from congrArg Subtype.val hEq,
      hilbert_Lp_normSq]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    change hsSq (Z x)=‖(Z0 : Lp (TensorCoordinates n) 2 (round n)) x‖^2
    rw [hx]
    rfl
  rw [hMass]
  exact pow_le_pow_left₀ (norm_nonneg _) (localSymProjection_norm T) 2

end YauGap.Recovery
