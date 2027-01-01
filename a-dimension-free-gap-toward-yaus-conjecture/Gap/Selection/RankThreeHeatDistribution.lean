module

public import Gap.Selection.RankThreeScaledJetSpace
public import Gap.Selection.DenseJetOperator

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

def rankThreeShiftLoad (t : ℝ) (U : SmoothRankThreeFields n) : SmoothRankThreeFields n :=
  ⟨rankThreeJetTest t (fun _ => 1) U.val,rankThreeJetTest_smooth t contDiff_const (smoothRankThree U)⟩

theorem rankThreeShiftLoad_dual (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (U : SmoothRankThreeFields n) :
    RankThreeDualBound t (rankThreeShiftLoad t U).val ‖rankThreeSobolevJet n t U‖ := by
  intro V hV
  let W : SmoothRankThreeFields n := ⟨V,hV⟩
  change |roundRankThreePair n (rankThreeJetTest t (fun _ => 1) U.val) W.val| ≤
    ‖rankThreeSobolevJet n t U‖ * rankThreeRoundH1 t W.val
  rw [← rankThreeSobolevJet_as_load hn ht U W,← rankThreeSobolevJet_norm ht W]
  exact abs_real_inner_le_norm _ _

theorem rankThree_primitive_pair_symm (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {F G : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    roundRankThreePair n F (rankThreeHeatPrimitiveSingle hn L G) =
      roundRankThreePair n G (rankThreeHeatPrimitiveSingle hn L F) := by
  rw [rankThreePrimitive_pair_integral hn hL hF.continuous hG,
    rankThreePrimitive_pair_integral hn hL hG.continuous hF]
  apply intervalIntegral.integral_congr
  intro l _
  change roundRankThreePair n F (rankThreeRotationHeat hn (Real.toNNReal l) G) =
    roundRankThreePair n G (rankThreeRotationHeat hn (Real.toNNReal l) F)
  exact (roundRankThreePair_heat_selfAdjoint hn _ hF hG).trans (roundRankThreePair_comm _ _)

theorem rankThree_primitive_distribution_exists (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    ∃ K : rankThreeSobolevSpace n t →L[ℝ] rankThreeSobolevSpace n t,
      ‖K‖ ≤ 2+L/t ∧ ∀ U : SmoothRankThreeFields n,
      K (rankThreeSobolevJet n t U) = rankThreeSobolevJet n t
        ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad t U).val,
          rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad t U))⟩ := by
  let J := rankThreeSobolevJet n t
  let P (U : SmoothRankThreeFields n) : SmoothRankThreeFields n :=
    ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad t U).val,
      rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad t U))⟩
  refine dense_symmetric_jet_operator_extension J (rankThreeSobolevJet_dense n t) (fun U => J (P U))
    (by positivity) ?_ ?_
  · intro U
    rw [rankThreeSobolevJet_norm ht.le (P U)]
    exact rankThreePrimitive_dual_to_H1 hn (smoothRankThree (rankThreeShiftLoad t U)) hL ht
      (norm_nonneg _) (rankThreeShiftLoad_dual hn ht.le U)
  · intro U V
    change ⟪J (P U),J V⟫_ℝ = ⟪J U,J (P V)⟫_ℝ
    rw [real_inner_comm (J V) (J (P U)),rankThreeSobolevJet_as_load hn ht.le V (P U),
      rankThreeSobolevJet_as_load hn ht.le U (P V)]
    exact rankThree_primitive_pair_symm hn hL (smoothRankThree (rankThreeShiftLoad t V))
      (smoothRankThree (rankThreeShiftLoad t U))

/-- Actual primitive of the physical heat acting on the Sobolev-dual
distribution represented by a Riesz vector at scale `t`. -/
def rankThreeDistributionPrimitive (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    rankThreeSobolevSpace n t →L[ℝ] rankThreeSobolevSpace n t :=
  (rankThree_primitive_distribution_exists hn ht hL).choose

theorem rankThreeDistributionPrimitive_norm (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    ‖rankThreeDistributionPrimitive hn ht hL‖ ≤ 2+L/t :=
  (rankThree_primitive_distribution_exists hn ht hL).choose_spec.1

theorem rankThreeDistributionPrimitive_eq (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (U : SmoothRankThreeFields n) :
    rankThreeDistributionPrimitive hn ht hL (rankThreeSobolevJet n t U) = rankThreeSobolevJet n t
      ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad t U).val,
        rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad t U))⟩ :=
  (rankThree_primitive_distribution_exists hn ht hL).choose_spec.2 U

theorem rankThreeDistributionPrimitive_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (Y : rankThreeSobolevSpace n t) (V : SmoothRankThreeFields n) :
    ⟪rankThreeDistributionPrimitive hn ht hL Y,rankThreeSobolevJet n t V⟫_ℝ =
      ⟪Y,rankThreeSobolevJet n t
        ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad t V).val,rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad t V))⟩⟫_ℝ := by
  let J := rankThreeSobolevJet n t
  let K := rankThreeDistributionPrimitive hn ht hL
  let Jv := J ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad t V).val,
    rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad t V))⟩
  change ⟪K Y,J V⟫_ℝ = ⟪Y,Jv⟫_ℝ
  exact (rankThreeSobolevJet_dense n t).induction_on Y
    (isClosed_eq (K.continuous.inner continuous_const) (continuous_id.inner continuous_const)) (fun U => by
      change ⟪K (J U),J V⟫_ℝ = ⟪J U,Jv⟫_ℝ
      have he := rankThreeDistributionPrimitive_eq hn ht hL U
      change K (J U) = _ at he
      rw [he]
      let PU : SmoothRankThreeFields n := ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad t U).val,
        rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad t U))⟩
      let PV : SmoothRankThreeFields n := ⟨rankThreeHeatPrimitiveSingle hn L (rankThreeShiftLoad t V).val,
        rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree (rankThreeShiftLoad t V))⟩
      change ⟪J PU,J V⟫_ℝ = ⟪J U,J PV⟫_ℝ
      rw [real_inner_comm (J V) (J PU),rankThreeSobolevJet_as_load hn ht.le V PU,
        rankThreeSobolevJet_as_load hn ht.le U PV]
      exact rankThree_primitive_pair_symm hn hL (smoothRankThree (rankThreeShiftLoad t V)) (smoothRankThree (rankThreeShiftLoad t U)))

end YauGap.Selection
