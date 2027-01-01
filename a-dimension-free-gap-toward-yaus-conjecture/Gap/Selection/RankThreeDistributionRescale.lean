module

public import Gap.Selection.LpFirstComponentScale
public import Gap.Selection.RankThreeDistributionBandJet

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

theorem rankThreeRescaleJet_smooth {t : ℝ} (ht : 0 < t) (U : SmoothRankThreeFields n) :
    scaleFirstSquare (Real.sqrt t) (rankThreeScaledFullJetLp t U) = rankThreeScaledFullJetLp 1 U := by
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t) (rankThreeScaledFullJetLp t U),
      rankThreeScaledFullJetLp_ae t U,rankThreeScaledFullJetLp_ae 1 U] with x h₁ h₂ h₃
  change scaleFirstSquare (Real.sqrt t) (rankThreeScaledFullJetLp t U) x = _
  rw [h₁,h₂,h₃,scaleFirstComponent_apply]
  unfold rankThreeScaledFullJet rankThreeScaledCutJet
  apply (WithLp.equiv 2 _).injective
  change (Real.sqrt t • ((Real.sqrt t⁻¹ * 1) • U.val x), (1:ℝ) • rankThreeJet U x) =
    ((Real.sqrt (1:ℝ)⁻¹*1) • U.val x,(1:ℝ) • rankThreeJet U x)
  rw [smul_smul,mul_one,← Real.sqrt_mul ht.le,mul_inv_cancel₀ ht.ne',Real.sqrt_one,inv_one,mul_one]
  rw [Real.sqrt_one]

theorem rankThreeRescaleJet_mem {t : ℝ} (ht : 0 < t) (U : rankThreeSobolevSpace n t) :
    scaleFirstSquare (Real.sqrt t) U.val ∈ rankThreeRoundH1JetClosure n := by
  let K := rankThreeRoundH1JetClosure n
  have hClosed : IsClosed {x : rankThreeSobolevSpace n t | scaleFirstSquare (Real.sqrt t) x.val ∈ K} :=
    (Submodule.isClosed_topologicalClosure _).preimage
      ((scaleFirstSquare (H := RankThree n) (E := RankThreeLieJetSpace n) (μ := round n) (Real.sqrt t)).continuous.comp
        continuous_subtypeVal)
  exact (rankThreeSobolevJet_dense n t).induction_on U hClosed (fun V => by
    change scaleFirstSquare (Real.sqrt t) (rankThreeScaledFullJetLp t V) ∈ K
    rw [rankThreeRescaleJet_smooth ht]
    exact rankThreeRoundH1JetClosure_mem (smoothRankThree V))

end YauGap.Selection
