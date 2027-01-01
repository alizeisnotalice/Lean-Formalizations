module
public import Gap.Selection.RankOneNativeRescale
public import Gap.Paper.FixedRankDistributionRescale
public import Gap.Selection.RankThreeUnscale
public import Gap.Selection.SeparableHilbertWeak

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace Metric
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Selection

open YauGap.Geometry YauGap.RankOne

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankUnscale_mem {t : ℝ} (ht : 0 < t) (Y : fixedRankSobolevSpace n rank 1) :
    scaleFirstSquare (Real.sqrt t⁻¹) Y.val ∈ fixedRankSobolevSpace n rank t := by
  let A : Lp (FixedRankValueJet n rank) 2 (round n) →L[ℝ] Lp (FixedRankValueJet n rank) 2 (round n) :=
    scaleFirstSquare (Real.sqrt t⁻¹)
  have hc : IsClosed {x : fixedRankSobolevSpace n rank 1 | A x.val ∈ fixedRankSobolevSpace n rank t} :=
    (Submodule.isClosed_topologicalClosure _).preimage (A.continuous.comp continuous_subtypeVal)
  exact (fixedRankSobolevJet_dense n rank 1).induction_on Y hc (fun W => by
    change scaleFirstSquare (Real.sqrt t⁻¹) (fixedRankScaledFullJetLp 1 W) ∈ fixedRankSobolevSpace n rank t
    rw [← fixedRankRescaleJet_smooth ht W,scaleFirstSquare_inverse ht]
    exact (fixedRankSobolevJet n rank t W).property)

def fixedRankUnscale (n rank : ℕ) {t : ℝ} (ht : 0 < t) :
    fixedRankSobolevSpace n rank 1 →L[ℝ] fixedRankSobolevSpace n rank t :=
  ((scaleFirstSquare (Real.sqrt t⁻¹)).comp (fixedRankSobolevSpace n rank 1).subtypeL).codRestrict _
    (fixedRankUnscale_mem ht)

theorem fixedRankUnscale_eq {t : ℝ} (ht : 0 < t) (W : SmoothFixedRankFields n rank) :
    fixedRankUnscale n rank ht (fixedRankSobolevJet n rank 1 W) = fixedRankSobolevJet n rank t W := by
  apply Subtype.ext
  change scaleFirstSquare (Real.sqrt t⁻¹) (fixedRankScaledFullJetLp 1 W) = fixedRankScaledFullJetLp t W
  rw [← fixedRankRescaleJet_smooth ht W,scaleFirstSquare_inverse ht]

theorem fixedRankUnscale_rescale {t : ℝ} (ht : 0 < t) (Y : fixedRankSobolevSpace n rank t) :
    fixedRankUnscale n rank ht (fixedRankRescale n rank ht Y) = Y :=
  Subtype.ext (scaleFirstSquare_inverse ht Y.val)


end YauGap.Selection
