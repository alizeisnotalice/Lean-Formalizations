module

public import Gap.Selection.LpFirstComponentScale
public import Gap.Paper.FixedRankDistributionBandJet

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankRescaleJet_smooth {t : ℝ} (ht : 0 < t) (U : SmoothFixedRankFields n rank) :
    scaleFirstSquare (Real.sqrt t) (fixedRankScaledFullJetLp t U) = fixedRankScaledFullJetLp 1 U := by
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t) (fixedRankScaledFullJetLp t U),
      fixedRankScaledFullJetLp_ae t U,fixedRankScaledFullJetLp_ae 1 U] with x h₁ h₂ h₃
  change scaleFirstSquare (Real.sqrt t) (fixedRankScaledFullJetLp t U) x = _
  rw [h₁,h₂,h₃,scaleFirstComponent_apply]
  unfold fixedRankScaledFullJet fixedRankScaledCutJet
  apply (WithLp.equiv 2 _).injective
  change (Real.sqrt t • ((Real.sqrt t⁻¹ * 1) • U.val x), (1:ℝ) • fixedRankJet U.val x) =
    ((Real.sqrt (1:ℝ)⁻¹*1) • U.val x,(1:ℝ) • fixedRankJet U.val x)
  rw [smul_smul,mul_one,← Real.sqrt_mul ht.le,mul_inv_cancel₀ ht.ne',Real.sqrt_one,inv_one,mul_one]
  rw [Real.sqrt_one]

theorem fixedRankRescaleJet_mem {t : ℝ} (ht : 0 < t) (U : fixedRankSobolevSpace n rank t) :
    scaleFirstSquare (Real.sqrt t) U.val ∈ fixedRankRoundH1JetClosure n rank := by
  let K := fixedRankRoundH1JetClosure n rank
  have hClosed : IsClosed {x : fixedRankSobolevSpace n rank t | scaleFirstSquare (Real.sqrt t) x.val ∈ K} :=
    (Submodule.isClosed_topologicalClosure _).preimage
      ((scaleFirstSquare (H := FixedRank n rank) (E := FixedRankLieJetSpace n rank) (μ := round n) (Real.sqrt t)).continuous.comp
        continuous_subtypeVal)
  exact (fixedRankSobolevJet_dense n rank t).induction_on U hClosed (fun V => by
    change scaleFirstSquare (Real.sqrt t) (fixedRankScaledFullJetLp t V) ∈ K
    rw [fixedRankRescaleJet_smooth ht]
    exact fixedRankRoundH1JetClosure_mem (smoothFixedRank V))


def fixedRankRescale (n rank : ℕ) {t : ℝ} (ht : 0 < t) :
    fixedRankSobolevSpace n rank t →L[ℝ] fixedRankSobolevSpace n rank 1 :=
  ((scaleFirstSquare (Real.sqrt t)).comp (fixedRankSobolevSpace n rank t).subtypeL).codRestrict _
    (fun U => (fixedRankRoundH1JetClosure_eq n rank) ▸ fixedRankRescaleJet_mem ht U)

theorem fixedRankRescale_eq {t : ℝ} (ht : 0 < t) (W : SmoothFixedRankFields n rank) :
    fixedRankRescale n rank ht (fixedRankSobolevJet n rank t W) = fixedRankSobolevJet n rank 1 W :=
  Subtype.ext (fixedRankRescaleJet_smooth ht W)

end YauGap.Selection
