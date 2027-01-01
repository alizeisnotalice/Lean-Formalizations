module

public import Gap.Paper.FixedRankScaledJetSpace
public import Gap.Paper.FixedRankMovingJet
public import Gap.Selection.DenseJetOperator

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

def fixedRankShiftLoad (t : ℝ) (U : SmoothFixedRankFields n rank) : SmoothFixedRankFields n rank :=
  ⟨fixedRankJetTest t (fun _ => 1) U.val,fixedRankJetTest_smooth t contDiff_const (smoothFixedRank U)⟩

theorem fixedRankShiftLoad_dual (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (U : SmoothFixedRankFields n rank) :
    FixedRankDualBound t (fixedRankShiftLoad t U).val ‖fixedRankSobolevJet n rank t U‖ := by
  intro V hV
  let W : SmoothFixedRankFields n rank := ⟨V,hV⟩
  change |roundFixedRankPair n (fixedRankJetTest t (fun _ => 1) U.val) W.val| ≤
    ‖fixedRankSobolevJet n rank t U‖ * fixedRankRoundH1 t W.val
  rw [← fixedRankSobolevJet_as_load hn ht U W,← fixedRankSobolevJet_norm ht W]
  exact abs_real_inner_le_norm _ _

theorem fixedRank_primitive_pair_symm (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {F G : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    roundFixedRankPair n F (fixedRankHeatPrimitiveSingle hn L G) =
      roundFixedRankPair n G (fixedRankHeatPrimitiveSingle hn L F) := by
  rw [fixedRankPrimitive_pair_integral hn hL hF.continuous hG,
    fixedRankPrimitive_pair_integral hn hL hG.continuous hF]
  apply intervalIntegral.integral_congr
  intro l _
  change roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G) =
    roundFixedRankPair n G (fixedRankRotationHeat hn (Real.toNNReal l) F)
  exact (roundFixedRankPair_heat_selfAdjoint hn _ hF hG).trans (roundFixedRankPair_comm _ _)

theorem fixedRank_primitive_distribution_exists (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    ∃ K : fixedRankSobolevSpace n rank t →L[ℝ] fixedRankSobolevSpace n rank t,
      ‖K‖ ≤ 2+L/t ∧ ∀ U : SmoothFixedRankFields n rank,
      K (fixedRankSobolevJet n rank t U) = fixedRankSobolevJet n rank t
        ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad t U).val,
          fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad t U))⟩ := by
  let J := fixedRankSobolevJet n rank t
  let P (U : SmoothFixedRankFields n rank) : SmoothFixedRankFields n rank :=
    ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad t U).val,
      fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad t U))⟩
  refine dense_symmetric_jet_operator_extension J (fixedRankSobolevJet_dense n rank t) (fun U => J (P U))
    (by positivity) ?_ ?_
  · intro U
    rw [fixedRankSobolevJet_norm ht.le (P U)]
    exact fixedRankPrimitive_dual_to_H1 hn (smoothFixedRank (fixedRankShiftLoad t U)) hL ht
      (norm_nonneg _) (fixedRankShiftLoad_dual hn ht.le U)
  · intro U V
    change ⟪J (P U),J V⟫_ℝ = ⟪J U,J (P V)⟫_ℝ
    rw [real_inner_comm (J V) (J (P U)),fixedRankSobolevJet_as_load hn ht.le V (P U),
      fixedRankSobolevJet_as_load hn ht.le U (P V)]
    exact fixedRank_primitive_pair_symm hn hL (smoothFixedRank (fixedRankShiftLoad t V))
      (smoothFixedRank (fixedRankShiftLoad t U))

/-- Actual primitive of the physical heat acting on the Sobolev-dual
distribution represented by a Riesz vector at scale `t`. -/
def fixedRankDistributionPrimitive (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    fixedRankSobolevSpace n rank t →L[ℝ] fixedRankSobolevSpace n rank t :=
  (fixedRank_primitive_distribution_exists (rank:=rank) hn ht hL).choose

theorem fixedRankDistributionPrimitive_norm (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    ‖fixedRankDistributionPrimitive (rank:=rank) hn ht hL‖ ≤ 2+L/t :=
  (fixedRank_primitive_distribution_exists (rank:=rank) hn ht hL).choose_spec.1

theorem fixedRankDistributionPrimitive_eq (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (U : SmoothFixedRankFields n rank) :
    fixedRankDistributionPrimitive (rank:=rank) hn ht hL (fixedRankSobolevJet n rank t U) = fixedRankSobolevJet n rank t
      ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad t U).val,
        fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad t U))⟩ :=
  (fixedRank_primitive_distribution_exists (rank:=rank) hn ht hL).choose_spec.2 U

theorem fixedRankDistributionPrimitive_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (Y : fixedRankSobolevSpace n rank t) (V : SmoothFixedRankFields n rank) :
    ⟪fixedRankDistributionPrimitive (rank:=rank) hn ht hL Y,fixedRankSobolevJet n rank t V⟫_ℝ =
      ⟪Y,fixedRankSobolevJet n rank t
        ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad t V).val,fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad t V))⟩⟫_ℝ := by
  let J := fixedRankSobolevJet n rank t
  let K := fixedRankDistributionPrimitive (rank:=rank) hn ht hL
  let Jv := J ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad t V).val,
    fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad t V))⟩
  change ⟪K Y,J V⟫_ℝ = ⟪Y,Jv⟫_ℝ
  exact (fixedRankSobolevJet_dense n rank t).induction_on Y
    (isClosed_eq (K.continuous.inner continuous_const) (continuous_id.inner continuous_const)) (fun U => by
      change ⟪K (J U),J V⟫_ℝ = ⟪J U,Jv⟫_ℝ
      have he := fixedRankDistributionPrimitive_eq (rank:=rank) hn ht hL U
      change K (J U) = _ at he
      rw [he]
      let PU : SmoothFixedRankFields n rank := ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad t U).val,
        fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad t U))⟩
      let PV : SmoothFixedRankFields n rank := ⟨fixedRankHeatPrimitiveSingle hn L (fixedRankShiftLoad t V).val,
        fixedRankHeatPrimitiveSingle_contDiff hn hL (smoothFixedRank (fixedRankShiftLoad t V))⟩
      change ⟪J PU,J V⟫_ℝ = ⟪J U,J PV⟫_ℝ
      rw [real_inner_comm (J V) (J PU),fixedRankSobolevJet_as_load hn ht.le V PU,
        fixedRankSobolevJet_as_load hn ht.le U PV]
      exact fixedRank_primitive_pair_symm hn hL (smoothFixedRank (fixedRankShiftLoad t V)) (smoothFixedRank (fixedRankShiftLoad t U)))

end YauGap.Selection
