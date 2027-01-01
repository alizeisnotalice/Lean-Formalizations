module

public import Gap.Geometry.RankThreePrimitiveValueTest
public import Gap.Selection.RankOneNativePrimitive

/-! # Physical divergence tests of the weak native current primitive -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.RankOne YauGap.Recovery YauGap.Moving
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def localDivergenceTest (hn : 0 < n) (W : SmoothSymTangentTensorFields n) : SmoothTangent n :=
  ⟨divTensor W.val,contDiff_divTensor (smoothSymTangent W).1,fun _ hx => divTensor_tangent hn W.val hx⟩

theorem nativeJetLp_one_eq_localCurrentJet {Y : SmoothTangent n} :
    nativeJetLp 1 Y = localCurrentJetOfSmooth (smoothTangent Y).1 := by
  apply Lp.ext
  filter_upwards [nativeJetLp_ae 1 Y,
    MemLp.coeFn_toLp (memLp_roundSupport (round_support n) (valueJet_cont (smoothTangent Y).1))] with x hx hy
  change nativeJetLp 1 Y x = localCurrentJetOfSmooth (smoothTangent Y).1 x
  rw [hx,show localCurrentJetOfSmooth (smoothTangent Y).1 x = valueJet Y.val x from hy]
  unfold nativeJet valueJet
  congr 2
  simp

theorem tangentReduce_divergence_pair (hn : 0 < n) (F : SmoothRankThreeFields n)
    (W : SmoothSymTangentTensorFields n) :
    roundVectorPair n (tangentReduce hn F).val (divTensor W.val) =
      roundRankThreePair n F.val (smoothEmbed n (localDivergenceTest hn W)).val := by
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  let Y := divTensor W.val x
  have hY : proj x Y = Y := proj_eq_self_of_tangent (divTensor_tangent hn W.val hx)
  change ⟪proj x (reduce n (F.val x)),Y⟫_ℝ = ⟪F.val x,embed n Y⟫_ℝ
  rw [proj_inner_swap,hY]
  exact (real_inner_comm _ _).trans ((reduce_pair Y (F.val x)).trans (real_inner_comm _ _))

set_option maxHeartbeats 1000000 in
theorem nativeJetLp_divergence_pair (hn : 0 < n) (J : rankThreeSobolevSpace n 1)
    (W : SmoothSymTangentTensorFields n) :
    ⟪localCurrentDerivativeLp n (rankOneNativeJet hn zero_lt_one J),smoothSymTangentToLp W⟫_ℝ =
      -⟪J.val,rankThreeValueTestLp (smoothEmbed n (localDivergenceTest hn W))⟫_ℝ := by
  let V := localCurrentDerivativeLp n
  let U := rankOneNativeJet hn zero_lt_one
  let Q := rankThreeValueTestLp (smoothEmbed n (localDivergenceTest hn W))
  have hClosed : IsClosed {J : rankThreeSobolevSpace n 1 |
      ⟪V (U J),smoothSymTangentToLp W⟫_ℝ = -⟪J.val,Q⟫_ℝ} :=
    isClosed_eq ((V.continuous.comp U.continuous).inner continuous_const)
      ((continuous_subtypeVal.inner continuous_const).neg)
  exact (rankThreeSobolevJet_dense n 1).induction_on J hClosed (fun F => by
    change ⟪localCurrentDerivativeLp n (rankOneNativeJet hn zero_lt_one (rankThreeSobolevJet n 1 F)),
      smoothSymTangentToLp W⟫_ℝ = -⟪(rankThreeSobolevJet n 1 F).val,Q⟫_ℝ
    rw [rankOneNativeJet_eq,nativeJetLp_one_eq_localCurrentJet,localCurrentJetOfSmooth_pair hn
      (smoothTangent (tangentReduce hn F)).1 (smoothTangent (tangentReduce hn F)).2 W]
    unfold Q
    rw [rankThreeSobolevJet_valuePair,tangentReduce_divergence_pair])

theorem nativePrimitive_divergence_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (Y : rankThreeSobolevSpace n t) (W : SmoothSymTangentTensorFields n) :
    ⟪localCurrentDerivativeLp n (rankOneNativeJet hn zero_lt_one
        (rankThreeRescale n ht (rankThreeDistributionPrimitive hn ht hL Y))),smoothSymTangentToLp W⟫_ℝ =
      -⟪Y,rankThreeSobolevJet n t (smoothEmbed n
        ⟨primitive hn L (divTensor W.val),primitive_smooth hn hL (contDiff_divTensor (smoothSymTangent W).1),
          primitive_tangent hn L (contDiff_divTensor (smoothSymTangent W).1).continuous
            (fun _ hx => divTensor_tangent hn W.val hx)⟩)⟫_ℝ := by
  rw [nativeJetLp_divergence_pair,rankThreePrimitive_value_test]
  apply congrArg Neg.neg
  apply congrArg (fun f : SmoothRankThreeFields n => ⟪Y,rankThreeSobolevJet n t f⟫_ℝ)
  apply Subtype.ext
  exact primitive_embed hn L (divTensor W.val)

end YauGap.Geometry
