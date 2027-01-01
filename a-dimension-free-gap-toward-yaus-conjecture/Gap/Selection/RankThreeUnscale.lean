module
public import Gap.Selection.RankOneNativeRescale
public import Gap.Selection.SeparableHilbertWeak

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace Metric
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Selection

open YauGap.Geometry YauGap.RankOne

variable {n : ℕ}

theorem scaleFirstSquare_inverse {X A B : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {μ : Measure X} {t : ℝ} (ht : 0 < t) (W : Lp (WithLp 2 (A × B)) 2 μ) :
    scaleFirstSquare (Real.sqrt t⁻¹) (scaleFirstSquare (Real.sqrt t) W) = W := by
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t⁻¹) (scaleFirstSquare (Real.sqrt t) W),
    scaleFirstSquare_ae (Real.sqrt t) W] with x h₁ h₂
  change scaleFirstSquare (Real.sqrt t⁻¹) (scaleFirstSquare (Real.sqrt t) W) x = W x
  rw [h₁,h₂,scaleFirstComponent_apply,scaleFirstComponent_apply]
  apply (WithLp.equiv 2 _).injective
  change (Real.sqrt t⁻¹ • (Real.sqrt t • (W x).fst),(W x).snd) =
    ((W x).fst,(W x).snd)
  rw [smul_smul,mul_comm,← Real.sqrt_mul ht.le,mul_inv_cancel₀ ht.ne',Real.sqrt_one,one_smul]

theorem rankThreeUnscale_mem {t : ℝ} (ht : 0 < t) (Y : rankThreeSobolevSpace n 1) :
    scaleFirstSquare (Real.sqrt t⁻¹) Y.val ∈ rankThreeSobolevSpace n t := by
  let A : Lp (RankThreeValueJet n) 2 (round n) →L[ℝ] Lp (RankThreeValueJet n) 2 (round n) :=
    scaleFirstSquare (Real.sqrt t⁻¹)
  have hc : IsClosed {x : rankThreeSobolevSpace n 1 | A x.val ∈ rankThreeSobolevSpace n t} :=
    (Submodule.isClosed_topologicalClosure _).preimage (A.continuous.comp continuous_subtypeVal)
  exact (rankThreeSobolevJet_dense n 1).induction_on Y hc (fun W => by
    change scaleFirstSquare (Real.sqrt t⁻¹) (rankThreeScaledFullJetLp 1 W) ∈ rankThreeSobolevSpace n t
    rw [← rankThreeRescaleJet_smooth ht W,scaleFirstSquare_inverse ht]
    exact (rankThreeSobolevJet n t W).property)

def rankThreeUnscale (n : ℕ) {t : ℝ} (ht : 0 < t) :
    rankThreeSobolevSpace n 1 →L[ℝ] rankThreeSobolevSpace n t :=
  ((scaleFirstSquare (Real.sqrt t⁻¹)).comp (rankThreeSobolevSpace n 1).subtypeL).codRestrict _
    (rankThreeUnscale_mem ht)

theorem rankThreeUnscale_eq {t : ℝ} (ht : 0 < t) (W : SmoothRankThreeFields n) :
    rankThreeUnscale n ht (rankThreeSobolevJet n 1 W) = rankThreeSobolevJet n t W := by
  apply Subtype.ext
  change scaleFirstSquare (Real.sqrt t⁻¹) (rankThreeScaledFullJetLp 1 W) = rankThreeScaledFullJetLp t W
  rw [← rankThreeRescaleJet_smooth ht W,scaleFirstSquare_inverse ht]

theorem rankThreeUnscale_rescale {t : ℝ} (ht : 0 < t) (Y : rankThreeSobolevSpace n t) :
    rankThreeUnscale n ht (rankThreeRescale n ht Y) = Y :=
  Subtype.ext (scaleFirstSquare_inverse ht Y.val)

theorem roundLp_two_secondCountable (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] : SecondCountableTopology (Lp E 2 (round n)) :=
  lp_two_secondCountable_of_compactSupport (isCompact_sphere (0 : Amb n) (Real.sqrt n))
    ((round_support n).mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx)

end YauGap.Selection
