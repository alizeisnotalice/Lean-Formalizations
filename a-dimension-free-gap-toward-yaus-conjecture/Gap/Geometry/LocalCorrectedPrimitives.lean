module

public import Gap.Geometry.LocalTensorPrimitives
public import Gap.Selection.RotationTensorPrimitiveTime
public import Gap.Selection.RotationTensorPairAdjoint

/-! # Moving the heat primitives in (M.17) onto their actual sources -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Transfer
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 850000 in
theorem localHeatCorrectedTensor_primitive_pairing (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let P := normalChargeTensor ρ A g
    let R := chargeGradientSource ρ A g
    LocalTensorPairedSources (localHeatCorrectedTensor hn h hg hs ht)
      (localCurlPrimitive hn t P) (localCurrentPrimitive hn t R) (localCurvaturePrimitive hn t P) := by
  dsimp only
  unfold LocalTensorPairedSources
  intro W hW hTW hSW
  let P := normalChargeTensor ρ A g
  let C := roundCurlRankThree P
  let R := chargeGradientSource ρ A g
  let K := tensorCurvatureSource P
  let Q : ℝ → Amb n → End n := fun r => tensorRotationHeat hn (Real.toNNReal r) W
  let c (r : ℝ) := rankThreeRotationHeat hn (Real.toNNReal r) C
  let v (r : ℝ) := vectorRotationHeat hn (Real.toNNReal r) R
  let k (r : ℝ) := tensorRotationHeat hn (Real.toNNReal r) K
  let X := roundCurlRankThree W
  let Y := divTensor W
  let f (r : ℝ) := roundRankThreePair n (c r) X
  let m (r : ℝ) := roundVectorPair n (v r) Y
  let p (r : ℝ) := roundTensorPair n (k r) W
  have hP : ContDiff ℝ ∞ P := normalChargeTensor_smooth h hg
  have hC : ContDiff ℝ ∞ C := roundCurlRankThree_contDiff hP
  have hR : ContDiff ℝ ∞ R := chargeCurrent_smooth h hg
  have hK : ContDiff ℝ ∞ K := tensorCurvatureSource_smooth hP
  have hX : ContDiff ℝ ∞ X := roundCurlRankThree_contDiff hW
  have hY : ContDiff ℝ ∞ Y := contDiff_divTensor hW
  have hc : Continuous (Function.uncurry c) := rankThreeRotationHeat_joint_continuous hn hC
  have hv : Continuous (Function.uncurry v) := vectorRotationHeat_joint_continuous hn hR.continuous
  have hk : Continuous (Function.uncurry k) := tensorRotationHeat_joint_continuous hn hK.continuous
  have hf : IntervalIntegrable f volume 0 t := jointIntervalIntegrable_round_time ht.le
    ((hc.comp continuous_swap).inner (hX.continuous.comp continuous_fst))
  have hm : IntervalIntegrable m volume 0 t := jointIntervalIntegrable_round_time ht.le
    ((hv.comp continuous_swap).inner (hY.continuous.comp continuous_fst))
  let T := (tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n).toContinuousLinearMap
  have hp : IntervalIntegrable p volume 0 t := jointIntervalIntegrable_round_time ht.le
    ((T.continuous.comp (hk.comp continuous_swap)).inner
      (T.continuous.comp (hW.continuous.comp continuous_fst)))
  have hcPair (r : ℝ) : (∫ x, halfCurlPair P (Q r) x ∂round n) = (1/2) * f r := by
    change (∫ x, halfCurlPair P (tensorRotationHeat hn (Real.toNNReal r) W) x ∂round n) = _
    simp_rw [halfCurlPair_heat hn _ hW,integral_const_mul]
    change (1/2)*roundRankThreePair n C (rankThreeRotationHeat hn (Real.toNNReal r) X) = (1/2)*f r
    rw [roundRankThreePair_heat_selfAdjoint hn _ hC hX]
  have hvPair (r : ℝ) : roundVectorPair n R (divTensor (Q r)) = m r := by
    have he : roundVectorPair n R (divTensor (Q r)) =
        roundVectorPair n R (vectorRotationHeat hn (Real.toNNReal r) Y) := by
      unfold roundVectorPair
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      rw [divTensor_rotationHeat hn _ hW]
    rw [he,roundVectorPair_heat_selfAdjoint hn _ hR.continuous hY.continuous]
  have hkPair (r : ℝ) : (∫ x, curvatureTensorPair P (Q r) x ∂round n) = p r := by
    have hT : TangentRoundTensor (Q r) := tensorRotationHeat_tangent hn _ hW.continuous hTW hSW
    have he : (∫ x, curvatureTensorPair P (Q r) x ∂round n) = roundTensorPair n K (Q r) := by
      unfold roundTensorPair
      apply integral_congr_ae
      exact (round_support n).mono fun x hx => (round_curvature_source_pair_pointwise hT hx).symm
    rw [he,roundTensorPair_heat_selfAdjoint_all hn _ hK.continuous hW.continuous]
  have hM := round_localHeatCorrectedTensor_sources hn h hg hW hTW hSW hs ht
  change roundTensorPair n (localHeatCorrectedTensor hn h hg hs ht) W =
      ∫ r in 0..t, ((∫ x, halfCurlPair P (Q r) x ∂round n) -
        roundVectorPair n R (divTensor (Q r)) + ∫ x, curvatureTensorPair P (Q r) x ∂round n) at hM
  simp_rw [hcPair,hvPair,hkPair] at hM
  rw [intervalIntegral.integral_add ((hf.const_mul (1/2)).sub hm) hp,
    intervalIntegral.integral_sub (hf.const_mul (1/2)) hm,intervalIntegral.integral_const_mul] at hM
  rw [hM]
  change (1/2)*(∫ r in 0..t,f r) - (∫ r in 0..t,m r) + (∫ r in 0..t,p r) =
    (1/2)*roundRankThreePair n (fun x => ∫ r in 0..t,c r x) X -
      roundVectorPair n (fun x => ∫ r in 0..t,v r x) Y +
      roundTensorPair n (fun x => ∫ r in 0..t,k r x) W
  rw [rankThreePair_timeIntegral ht.le hc hX.continuous,
    roundVectorPair_timeIntegral ht.le hv hY.continuous,
    roundTensorPair_time_integral ht.le hk hW.continuous]

end YauGap.Geometry
