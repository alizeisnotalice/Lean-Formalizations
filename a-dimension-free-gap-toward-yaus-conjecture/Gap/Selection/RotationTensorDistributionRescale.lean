module

public import Gap.Selection.LpFirstComponentScale
public import Gap.Selection.RotationTensorDistributionBandJet

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

theorem tensorRescaleJet_smooth {t : ℝ} (ht : 0 < t) (U : SmoothTensorFields n) :
    scaleFirstSquare (Real.sqrt t) (tensorScaledFullJetLp t U) = tensorScaledFullJetLp 1 U := by
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t) (tensorScaledFullJetLp t U),
      tensorScaledFullJetLp_ae t U,tensorScaledFullJetLp_ae 1 U] with x h₁ h₂ h₃
  change scaleFirstSquare (Real.sqrt t) (tensorScaledFullJetLp t U) x = _
  rw [h₁,h₂,h₃,scaleFirstComponent_apply]
  unfold tensorScaledFullJet tensorScaledCutJet
  apply (WithLp.equiv 2 _).injective
  change (Real.sqrt t • ((Real.sqrt t⁻¹ * 1) • Geometry.tensorCoordinates (U.val x)), (1:ℝ) • rotationTensorJet U x) =
    ((Real.sqrt (1:ℝ)⁻¹*1) • Geometry.tensorCoordinates (U.val x),(1:ℝ) • rotationTensorJet U x)
  rw [smul_smul,mul_one,← Real.sqrt_mul ht.le,mul_inv_cancel₀ ht.ne',Real.sqrt_one,inv_one,mul_one]
  rw [Real.sqrt_one]

set_option maxHeartbeats 800000 in
theorem tensorRescaleJet_mem {t : ℝ} (ht : 0 < t) (U : tensorSobolevSpace n t) :
    scaleFirstSquare (Real.sqrt t) U.val ∈ tensorRoundH1JetClosure n := by
  let K := tensorRoundH1JetClosure n
  have hClosed : IsClosed {x : tensorSobolevSpace n t | scaleFirstSquare (Real.sqrt t) x.val ∈ K} :=
    (Submodule.isClosed_topologicalClosure _).preimage
      ((scaleFirstSquare (H := TensorCoordinates n) (E := TensorLieJet n) (μ := round n) (Real.sqrt t)).continuous.comp
        continuous_subtypeVal)
  exact (tensorSobolevJet_dense n t).induction_on U hClosed (fun V => by
    change scaleFirstSquare (Real.sqrt t) (tensorScaledFullJetLp t V) ∈ K
    rw [tensorRescaleJet_smooth ht]
    exact tensorRoundH1JetClosure_mem (smoothTensor V))

end YauGap.Selection
