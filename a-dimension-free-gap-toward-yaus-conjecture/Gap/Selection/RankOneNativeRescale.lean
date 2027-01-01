module
public import Gap.Selection.RankOneNativeJet
public import Gap.Selection.RankThreeDistributionM15

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.RankOne

open YauGap.Geometry YauGap.Selection YauGap.Moving
variable {n : ℕ}

theorem rankThreeRoundH1JetClosure_eq (n : ℕ) :
    rankThreeRoundH1JetClosure n = rankThreeSobolevSpace n 1 := by
  unfold rankThreeRoundH1JetClosure rankThreeSobolevSpace
  congr 1
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨U,rfl⟩
    exact ⟨⟨U.val,U.property⟩,rfl⟩
  · rintro _ ⟨U,rfl⟩
    exact Submodule.subset_span ⟨⟨U.val,U.property⟩,rfl⟩

def rankThreeRescale (n : ℕ) {t : ℝ} (ht : 0 < t) :
    rankThreeSobolevSpace n t →L[ℝ] rankThreeSobolevSpace n 1 :=
  ((scaleFirstSquare (Real.sqrt t)).comp (rankThreeSobolevSpace n t).subtypeL).codRestrict _
    (fun U => (rankThreeRoundH1JetClosure_eq n) ▸ rankThreeRescaleJet_mem ht U)

theorem rankThreeRescale_eq {t : ℝ} (ht : 0 < t) (W : SmoothRankThreeFields n) :
    rankThreeRescale n ht (rankThreeSobolevJet n t W) = rankThreeSobolevJet n 1 W :=
  Subtype.ext (rankThreeRescaleJet_smooth ht W)

theorem nativeJetLp_rescale {t : ℝ} (ht : 0 < t) (W : SmoothTangent n) :
    scaleFirstSquare (Real.sqrt t) (nativeJetLp t W) = nativeJetLp 1 W := by
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t) (nativeJetLp t W),nativeJetLp_ae t W,nativeJetLp_ae 1 W]
    with x h₁ h₂ h₃
  change scaleFirstSquare (Real.sqrt t) (nativeJetLp t W) x = _
  rw [h₁,h₂,h₃,scaleFirstComponent_apply]
  unfold nativeJet
  apply (WithLp.equiv 2 _).injective
  change (Real.sqrt t • (Real.sqrt t⁻¹ • W.val x),derivative W.val x) =
    (Real.sqrt (1:ℝ)⁻¹ • W.val x,derivative W.val x)
  rw [smul_smul,← Real.sqrt_mul ht.le,mul_inv_cancel₀ ht.ne',inv_one]

theorem rankOneNativeJet_rescale (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (Y : rankThreeSobolevSpace n t) :
    rankOneNativeJet hn zero_lt_one (rankThreeRescale n ht Y) =
      scaleFirstSquare (Real.sqrt t) (rankOneNativeJet hn ht Y) := by
  let j := rankThreeSobolevJet n t
  let P := rankOneNativeJet hn zero_lt_one
  let R := rankThreeRescale n ht
  let Q := rankOneNativeJet hn ht
  let S : Lp (ValueJet n) 2 (round n) →L[ℝ] Lp (ValueJet n) 2 (round n) :=
    scaleFirstSquare (Real.sqrt t)
  have hC : IsClosed {y : rankThreeSobolevSpace n t | P (R y) = S (Q y)} :=
    isClosed_eq (P.continuous.comp R.continuous) (S.continuous.comp Q.continuous)
  exact (rankThreeSobolevJet_dense n t).induction_on Y hC (fun W => by
    change rankOneNativeJet hn zero_lt_one (rankThreeRescale n ht (j W)) =
      scaleFirstSquare (Real.sqrt t) (rankOneNativeJet hn ht (j W))
    rw [rankThreeRescale_eq ht W,rankOneNativeJet_eq,rankOneNativeJet_eq]
    exact (nativeJetLp_rescale ht (tangentReduce hn W)).symm)

theorem rankOneNativeJet_unscale (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (Y : rankThreeSobolevSpace n t) :
    rankOneNativeJet hn ht Y = scaleFirstSquare (Real.sqrt t⁻¹)
      (rankOneNativeJet hn zero_lt_one (rankThreeRescale n ht Y)) := by
  rw [rankOneNativeJet_rescale hn ht Y]
  let W := rankOneNativeJet hn ht Y
  change W = scaleFirstSquare (Real.sqrt t⁻¹) (scaleFirstSquare (Real.sqrt t) W)
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t⁻¹) (scaleFirstSquare (Real.sqrt t) W),
    scaleFirstSquare_ae (Real.sqrt t) W] with x h₁ h₂
  change W x = scaleFirstSquare (Real.sqrt t⁻¹) (scaleFirstSquare (Real.sqrt t) W) x
  rw [h₁,h₂,scaleFirstComponent_apply,scaleFirstComponent_apply]
  apply (WithLp.equiv 2 _).injective
  change ((W x).fst,(W x).snd) =
    (Real.sqrt t⁻¹ • (Real.sqrt t • (W x).fst),(W x).snd)
  rw [smul_smul,mul_comm,← Real.sqrt_mul ht.le,mul_inv_cancel₀ ht.ne',Real.sqrt_one,one_smul]

end YauGap.RankOne
