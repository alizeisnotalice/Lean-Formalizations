module

public import Gap.Geometry.WeakLocalTensorCompatibility
public import Gap.Selection.RankThreeBorelM15

/-! # Physical value tests of the rank-three weak heat primitive -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.RankOne YauGap.Moving YauGap.Recovery
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def rankThreeValueTest (W : SmoothRankThreeFields n) (x : Amb n) : RankThreeValueJet n :=
  WithLp.toLp 2 (W.val x,0)

theorem rankThreeValueTest_cont (W : SmoothRankThreeFields n) : Continuous (rankThreeValueTest W) :=
  (WithLp.prod_continuous_toLp 2 (RankThree n) (RankThreeLieJetSpace n)).comp
    ((smoothRankThree W).continuous.prodMk continuous_const)

def rankThreeValueTestLp (W : SmoothRankThreeFields n) : Lp (RankThreeValueJet n) 2 (round n) :=
  (memLp_roundSupport (round_support n) (rankThreeValueTest_cont W)).toLp (rankThreeValueTest W)

theorem rankThreeValueTestLp_ae (W : SmoothRankThreeFields n) :
    rankThreeValueTestLp W =ᵐ[round n] rankThreeValueTest W := MemLp.coeFn_toLp _

theorem rankThreeSobolevJet_valuePair (U W : SmoothRankThreeFields n) :
    ⟪(rankThreeSobolevJet n 1 U).val,rankThreeValueTestLp W⟫_ℝ = roundRankThreePair n U.val W.val := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rankThreeScaledFullJetLp_ae 1 U,rankThreeValueTestLp_ae W] with x hu hw
  change ⟪rankThreeScaledFullJetLp 1 U x,rankThreeValueTestLp W x⟫_ℝ = _
  rw [hu,hw,rankThreeScaledFullJet,rankThreeScaledCutJet,rankThreeValueTest,WithLp.prod_inner_apply]
  change ⟪(Real.sqrt (1:ℝ)⁻¹*1) • U.val x,W.val x⟫_ℝ + ⟪_,(0 : RankThreeLieJetSpace n)⟫_ℝ = _
  simp

set_option maxHeartbeats 1150000 in
theorem rankThreePrimitive_value_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (Y : rankThreeSobolevSpace n t) (W : SmoothRankThreeFields n) :
    ⟪(rankThreeRescale n ht (rankThreeDistributionPrimitive hn ht hL Y)).val,rankThreeValueTestLp W⟫_ℝ =
      ⟪Y,rankThreeSobolevJet n t
        ⟨rankThreeHeatPrimitiveSingle hn L W.val,
          rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree W)⟩⟫_ℝ := by
  let U : SmoothRankThreeFields n :=
    ⟨rankThreeHeatPrimitiveSingle hn L W.val,rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree W)⟩
  let P := rankThreeDistributionPrimitive hn ht hL
  let R := rankThreeRescale n ht
  let J := rankThreeSobolevJet n t
  have hC : IsClosed {y : rankThreeSobolevSpace n t |
      ⟪(R (P y)).val,rankThreeValueTestLp W⟫_ℝ = ⟪y,J U⟫_ℝ} :=
    isClosed_eq ((continuous_subtypeVal.comp (R.continuous.comp P.continuous)).inner continuous_const)
      (continuous_id.inner continuous_const)
  exact (rankThreeSobolevJet_dense n t).induction_on Y hC (fun V => by
    let XV : SmoothRankThreeFields n := ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad t V).val,
      rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad t V))⟩
    change ⟪(R (P (J V))).val,rankThreeValueTestLp W⟫_ℝ = ⟪J V,J U⟫_ℝ
    have hP : P (J V) = J XV := rankThreeDistributionPrimitive_eq hn ht hL V
    have hR : R (J XV) = rankThreeSobolevJet n 1 XV := rankThreeRescale_eq ht XV
    rw [hP,hR,rankThreeSobolevJet_valuePair,rankThreeSobolevJet_as_load hn ht.le,roundRankThreePair_comm XV.val W.val]
    exact rankThree_primitive_pair_symm hn hL (smoothRankThree W) (smoothRankThree (rankThreeShiftLoad t V)))

theorem rankThreeValueTestLp_curl (W : SmoothSymTangentTensorFields n) :
    rankThreeValueTestLp ⟨roundCurlRankThree W.val,roundCurlRankThree_contDiff (smoothSymTangent W).1⟩ =
      curlTestJetLp W := rfl

end YauGap.Geometry
