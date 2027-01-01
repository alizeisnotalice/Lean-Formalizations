module

public import Gap.Geometry.TensorBorelPrimitive
public import Gap.Geometry.WeakCorrectedTensorGraph

/-! # Physical value tests of the rank-two weak heat primitive -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving YauGap.Recovery
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

theorem tensorSobolevJet_valuePair (U W : SmoothTensorFields n) :
    (∫ x, ⟪localCurvatureValueLp n (tensorSobolevJet n 1 U).val x,tensorCoordinates (W.val x)⟫_ℝ ∂round n)
      = roundTensorPair n U.val W.val := by
  let F := WithLp.fstL 2 ℝ (TensorCoordinates n) (TensorLieJet n)
  apply integral_congr_ae
  filter_upwards [tensorScaledFullJetLp_ae 1 U, ContinuousLinearMap.coeFn_compLpL F (tensorSobolevJet n 1 U).val] with x hu hx
  change ⟪F.compLpL 2 (round n) (tensorSobolevJet n 1 U).val x,tensorCoordinates (W.val x)⟫_ℝ = _
  rw [hx]
  change ⟪F (tensorScaledFullJetLp 1 U x),tensorCoordinates (W.val x)⟫_ℝ = _
  rw [hu]
  change ⟪(Real.sqrt (1:ℝ)⁻¹ * 1) • tensorCoordinates (U.val x),tensorCoordinates (W.val x)⟫_ℝ = _
  simp

def tensorVolumeValueTest (W : SmoothTensorFields n) : Lp (TensorCoordinates n) 2 (round n) :=
  (memLp_roundSupport (round_support n)
    (tensorCoordinates.toContinuousLinearMap.continuous.comp (smoothTensor W).continuous)).toLp
      (fun x => tensorCoordinates (W.val x))

theorem tensorVolumeValueTest_ae (W : SmoothTensorFields n) :
    tensorVolumeValueTest W =ᵐ[round n] fun x => tensorCoordinates (W.val x) := MemLp.coeFn_toLp _

theorem tensorSobolevJet_valuePair_lp (U W : SmoothTensorFields n) :
    ⟪localCurvatureValueLp n (tensorSobolevJet n 1 U).val,tensorVolumeValueTest W⟫_ℝ =
      roundTensorPair n U.val W.val := by
  rw [L2.inner_def,← tensorSobolevJet_valuePair]
  apply integral_congr_ae
  filter_upwards [tensorVolumeValueTest_ae W] with x hx
  rw [hx]

set_option maxHeartbeats 1150000 in
theorem tensorPrimitive_value_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (Y : tensorSobolevSpace n t) (W : SmoothTensorFields n) :
    ⟪localCurvatureValueLp n (tensorRescale n ht (tensorDistributionPrimitive hn ht hL Y)).val,
        tensorVolumeValueTest W⟫_ℝ =
      ⟪Y,tensorSobolevJet n t
        ⟨tensorHeatPrimitive hn L W.val,tensorHeatPrimitive_smooth hn hL (smoothTensor W)⟩⟫_ℝ := by
  let U : SmoothTensorFields n :=
    ⟨tensorHeatPrimitive hn L W.val,tensorHeatPrimitive_smooth hn hL (smoothTensor W)⟩
  let P := tensorDistributionPrimitive hn ht hL
  let R := tensorRescale n ht
  let J := tensorSobolevJet n t
  let V := localCurvatureValueLp n
  have hC : IsClosed {y : tensorSobolevSpace n t |
      ⟪V (R (P y)).val,tensorVolumeValueTest W⟫_ℝ = ⟪y,J U⟫_ℝ} :=
    isClosed_eq ((V.continuous.comp (continuous_subtypeVal.comp (R.continuous.comp P.continuous))).inner continuous_const)
      (continuous_id.inner continuous_const)
  exact (tensorSobolevJet_dense n t).induction_on Y hC (fun F => by
    let XF : SmoothTensorFields n := ⟨tensorHeatPrimitive hn L (tensorShiftLoad t F).val,
      tensorHeatPrimitive_smooth hn hL (smoothTensor (tensorShiftLoad t F))⟩
    change ⟪V (R (P (J F))).val,tensorVolumeValueTest W⟫_ℝ = ⟪J F,J U⟫_ℝ
    have hP : P (J F) = J XF := tensorDistributionPrimitive_eq hn ht hL F
    have hR : R (J XF) = tensorSobolevJet n 1 XF := tensorRescale_eq ht XF
    rw [hP,hR,tensorSobolevJet_valuePair_lp,tensorSobolevJet_as_load hn ht.le,roundTensorPair_comm XF.val W.val]
    exact tensor_primitive_pair_symm hn hL (smoothTensor W) (smoothTensor (tensorShiftLoad t F)))

theorem tensorVolumeValueTest_eq (W : SmoothSymTangentTensorFields n) :
    tensorVolumeValueTest ⟨W.val,(smoothSymTangent W).1⟩ = smoothSymTangentToLp W := rfl

end YauGap.Geometry
