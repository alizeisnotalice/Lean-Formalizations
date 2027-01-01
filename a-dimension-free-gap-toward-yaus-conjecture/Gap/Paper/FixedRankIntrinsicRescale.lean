module
public import Gap.Paper.FixedRankIntrinsicReadout
public import Gap.Paper.FixedRankBorelPrimitive

@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Geometry
set_option maxHeartbeats 4500000
variable {n rank : ℕ}

theorem fixedRankCovJetLp_rescale {t : ℝ} (ht : 0 < t) (W : SmoothFixedRankFields n rank) :
    scaleFirstSquare (Real.sqrt t⁻¹) (fixedRankCovJetLp 1 W) = fixedRankCovJetLp t W := by
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t⁻¹) (fixedRankCovJetLp 1 W),
    fixedRankCovJetLp_ae 1 W,fixedRankCovJetLp_ae t W] with x h₁ h₂ h₃
  change scaleFirstSquare (Real.sqrt t⁻¹) (fixedRankCovJetLp 1 W) x = _
  rw [h₁,h₂,h₃,scaleFirstComponent_apply]
  unfold fixedRankCovJetField
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change Real.sqrt t⁻¹ • (Real.sqrt (1:ℝ)⁻¹ • W.val x) = Real.sqrt t⁻¹ • W.val x
    rw [inv_one,Real.sqrt_one,one_smul]
  · rfl

/-- Both physical jets are the literal same weak tensor, expressed using
the scaled value at t versus the unscaled H¹ representation. -/
theorem fixedRankIntrinsicReadout_rescale (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (Y : fixedRankSobolevSpace n rank t) :
    scaleFirstSquare (Real.sqrt t⁻¹)
      (fixedRankIntrinsicReadout n rank hn 1 (fixedRankRescale n rank ht Y)).val =
        (fixedRankIntrinsicReadout n rank hn t Y).val := by
  let A := fixedRankIntrinsicReadout n rank hn 1
  let B := fixedRankIntrinsicReadout n rank hn t
  let S := fixedRankRescale n rank ht
  have hc : IsClosed {U : fixedRankSobolevSpace n rank t |
    scaleFirstSquare (Real.sqrt t⁻¹) (A (S U)).val = (B U).val} :=
    isClosed_eq ((scaleFirstSquare (Real.sqrt t⁻¹)).continuous.comp
      (continuous_subtypeVal.comp (A.continuous.comp S.continuous)))
      (continuous_subtypeVal.comp B.continuous)
  exact (fixedRankSobolevJet_dense n rank t).induction_on Y hc (fun W => by
    change scaleFirstSquare (Real.sqrt t⁻¹) (A (S (fixedRankSobolevJet n rank t W))).val =
      (B (fixedRankSobolevJet n rank t W)).val
    rw [fixedRankRescale_eq ht W,fixedRankIntrinsicReadout_smooth hn zero_lt_one le_rfl W,
      fixedRankIntrinsicReadout_smooth hn ht ht₁ W]
    exact fixedRankCovJetLp_rescale ht (tangentFixedRankForget n rank (smoothFixedRankTangentProject hn W)))

theorem fixedRankIntrinsicReadout_norm_le (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (Y : fixedRankSobolevSpace n rank t) :
    ‖fixedRankIntrinsicReadout n rank hn t Y‖ ≤ ‖Y‖ :=
  ((fixedRankIntrinsicReadout n rank hn t).le_opNorm Y).trans
    ((mul_le_mul_of_nonneg_right (fixedRankIntrinsicReadout_norm hn ht ht₁) (norm_nonneg Y)).trans_eq (one_mul _))

end YauGap.Selection
