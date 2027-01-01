module
public import Gap.Recovery.ActualPhaseRankThreeHeatDifference
public import Gap.Selection.RankThreeTangentDual

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal InnerProductSpace ContDiff Topology
set_option maxHeartbeats 2000000
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s c C T : ℝ} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

/-- Actual M7 on the true heat difference of the P25 rank-three test,
with the required ε^(.49) gain and absolute dimension-free constant. -/
theorem actual_phase_heat_difference_trace (B : Transport.Range S c C T)
    {t ε : ℝ} (ht : t∈Ioc 0 T) (hε : ε∈Ioc 0 1) (hsmall : ε*t≤1)
    (Y : SmoothRankThreeFields n) (hY : TangentRankThree Y.val) :
    let Z := Y.val-rankThreeRotationHeat hn (ε*t).toNNReal Y.val
    (∫ x in centralBand c C s S.scale t,S.weight x*‖Z x‖^2 ∂weighted ρ)≤
      6*Components.traceConstant C*s*ε^(49/100:ℝ)*‖rankThreeSobolevJet n t Y‖^2 := by
  let Z := Y.val-rankThreeRotationHeat hn (ε*t).toNNReal Y.val
  have hQ := rankThreeRotationHeat_contDiff hn (ε*t).toNNReal (smoothRankThree Y)
  let R : SmoothRankThreeFields n := ⟨Z,(smoothRankThree Y).sub hQ⟩
  have hZ : TangentRankThree Z := by
    have h1 : Y.val∈SmoothTangentRankThree n := ⟨smoothRankThree Y,hY⟩
    have h2 : rankThreeRotationHeat hn (ε*t).toNNReal Y.val∈SmoothTangentRankThree n :=
      ⟨hQ,rankThreeRotationHeat_tangent hn _ (smoothRankThree Y) hY⟩
    exact ((SmoothTangentRankThree n).sub_mem h1 h2).2
  have hTrace := common_rank_three_trace B ht hε hsmall R hZ
  have hH := phase_rankThree_heat_difference_hOne hn (smoothRankThree Y) ht.1 (mul_pos hε.1 ht.1)
  rw [rankThreeSobolevJet_norm (mul_pos hε.1 ht.1).le] at hTrace
  rw [rankThreeSobolevJet_norm ht.1.le]
  have hC := Components.traceConstant_nonneg (B.hc.trans_le B.hcc).le
  refine hTrace.trans ?_
  change Components.traceConstant C*s*ε^(49/100:ℝ)*rankThreeRoundH1 (ε*t) Z^2≤_
  exact (mul_le_mul_of_nonneg_left hH (mul_nonneg (mul_nonneg hC B.hs.le) (Real.rpow_nonneg hε.1.le _))).trans_eq (by ring)

end YauGap.Recovery
