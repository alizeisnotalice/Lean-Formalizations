module

public import Gap.Geometry.WeakAngularHeatPairs
public import Gap.Geometry.SmoothVolumeDensity
public import Gap.Geometry.RankThreePrimitiveValueTest

/-! # Actual L² curl pairings and the distributed rotation primitive agree -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.RankOne
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

def rankThreeVolumeValue {t : ℝ} (ht : 0 < t) :
    rankThreeSobolevSpace n t →L[ℝ] Lp (RankThree n) 2 (round n) :=
  (WithLp.fstL 2 ℝ (RankThree n) (RankThreeLieJetSpace n)).compLpL 2 (round n) |>.comp
    (((rankThreeSobolevSpace n 1).subtypeL).comp (rankThreeRescale n ht))

theorem rankThreeVolumeValue_ae {t : ℝ} (ht : 0 < t) (Y : rankThreeSobolevSpace n t) :
    rankThreeVolumeValue ht Y =ᵐ[round n] fun x => ((rankThreeRescale n ht Y).val x).fst :=
  (WithLp.fstL 2 ℝ (RankThree n) (RankThreeLieJetSpace n)).coeFn_compLpL ((rankThreeRescale n ht Y).val)

theorem rankThreeVolumeValue_smooth {t : ℝ} (ht : 0 < t) (F : SmoothRankThreeFields n) :
    rankThreeVolumeValue ht (rankThreeSobolevJet n t F) = smoothVolumeL2 F := by
  apply Lp.ext
  filter_upwards [rankThreeVolumeValue_ae ht (rankThreeSobolevJet n t F),
    rankThreeScaledFullJetLp_ae 1 F,smoothVolumeL2_ae F] with x hValue hJet hF
  rw [hValue,rankThreeRescale_eq ht F]
  change ((rankThreeScaledFullJetLp 1 F) x).fst = _
  rw [hJet,hF]
  simp [rankThreeScaledFullJet,rankThreeScaledCutJet,WithLp.fst]

theorem rankThreeVolumeValue_test {t : ℝ} (ht : 0 < t) (Y : rankThreeSobolevSpace n t)
    (F : SmoothRankThreeFields n) :
    ⟪rankThreeVolumeValue ht Y,smoothVolumeL2 F⟫_ℝ =
      ⟪(rankThreeRescale n ht Y).val,rankThreeValueTestLp F⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rankThreeVolumeValue_ae ht Y,smoothVolumeL2_ae F,rankThreeValueTestLp_ae F] with x hx hy hz
  rw [hx,hy,hz,rankThreeValueTest,WithLp.prod_inner_apply]
  simp

theorem angularRankThreePair_time_test (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    (V : Lp (RankThree n) 2 (round n)) (F : SmoothRankThreeFields n) :
    angularRankThreePair (rotationTimeMixture hn 0 L) V (smoothVolumeL2 F) =
      ⟪V,smoothVolumeL2 (⟨rankThreeHeatPrimitiveSingle hn L F.val,
        rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree F)⟩ : SmoothRankThreeFields n)⟫_ℝ := by
  let H : SmoothRankThreeFields n := ⟨rankThreeHeatPrimitiveSingle hn L F.val,
    rankThreeHeatPrimitiveSingle_contDiff hn hL (smoothRankThree F)⟩
  have hClosed : IsClosed {V : Lp (RankThree n) 2 (round n) |
      angularRankThreePair (rotationTimeMixture hn 0 L) V (smoothVolumeL2 F) = ⟪V,smoothVolumeL2 H⟫_ℝ} :=
    isClosed_eq ((angularRankThreePair (rotationTimeMixture hn 0 L)).continuous.clm_apply continuous_const)
      (continuous_id.inner continuous_const)
  refine (smoothVolumeL2_denseRange (n := n) (E := RankThree n)).induction_on V hClosed ?_
  intro W
  change angularRankThreePair (rotationTimeMixture hn 0 L) (smoothVolumeL2 W) (smoothVolumeL2 F) =
    ⟪smoothVolumeL2 W,smoothVolumeL2 H⟫_ℝ
  unfold angularRankThreePair
  rw [weakRotationVolumePair_interval hn hL,L2.inner_def]
  have hRep : (∫ x,⟪smoothVolumeL2 W x,smoothVolumeL2 H x⟫_ℝ ∂round n) =
      roundRankThreePair n W.val H.val := by
    apply integral_congr_ae
    filter_upwards [smoothVolumeL2_ae W,smoothVolumeL2_ae H] with x hW hH
    rw [hW,hH]
  rw [hRep,rankThreePrimitive_pair_integral hn hL (smoothRankThree W).continuous (smoothRankThree F)]
  apply intervalIntegral.integral_congr
  intro l _
  exact angularRankThreePair_heat hn _ (smoothRankThree W).continuous (smoothRankThree F).continuous
    (smoothVolumeL2_ae W) (smoothVolumeL2_ae F)

theorem angularRankThreePair_dual_primitive (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (U V : Lp (RankThree n) 2 (round n)) (X Y : rankThreeSobolevSpace n t)
    (hX : ∀ F : SmoothRankThreeFields n, ⟪X,rankThreeSobolevJet n t F⟫_ℝ = ⟪U,smoothVolumeL2 F⟫_ℝ)
    (hY : ∀ F : SmoothRankThreeFields n, ⟪Y,rankThreeSobolevJet n t F⟫_ℝ = ⟪V,smoothVolumeL2 F⟫_ℝ) :
    angularRankThreePair (rotationTimeMixture hn 0 L) U V = ⟪Y,rankThreeDistributionPrimitive hn ht hL X⟫_ℝ := by
  let P := rankThreeDistributionPrimitive hn ht hL X
  have hLTwo : angularRankThreePair (rotationTimeMixture hn 0 L) U V = ⟪V,rankThreeVolumeValue ht P⟫_ℝ := by
    have hClosed : IsClosed {V : Lp (RankThree n) 2 (round n) |
        angularRankThreePair (rotationTimeMixture hn 0 L) U V = ⟪V,rankThreeVolumeValue ht P⟫_ℝ} :=
      isClosed_eq (ContinuousLinearMap.continuous _) (continuous_id.inner continuous_const)
    refine (smoothVolumeL2_denseRange (n := n) (E := RankThree n)).induction_on V hClosed ?_
    intro F
    change angularRankThreePair (rotationTimeMixture hn 0 L) U (smoothVolumeL2 F) =
      ⟪smoothVolumeL2 F,rankThreeVolumeValue ht P⟫_ℝ
    rw [angularRankThreePair_time_test hn hL U F]
    symm
    calc
      _ = ⟪rankThreeVolumeValue ht P,smoothVolumeL2 F⟫_ℝ := real_inner_comm _ _
      _ = _ := by
        rw [rankThreeVolumeValue_test ht P F]
        change ⟪(rankThreeRescale n ht (rankThreeDistributionPrimitive hn ht hL X)).val,rankThreeValueTestLp F⟫_ℝ = _
        rw [rankThreePrimitive_value_test hn ht hL X F,hX]
  rw [hLTwo]
  symm
  change ⟪Y,P⟫_ℝ = ⟪V,rankThreeVolumeValue ht P⟫_ℝ
  have hClosed : IsClosed {Z : rankThreeSobolevSpace n t |
      ⟪Y,Z⟫_ℝ = ⟪V,rankThreeVolumeValue ht Z⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner (rankThreeVolumeValue ht).continuous)
  refine (rankThreeSobolevJet_dense n t).induction_on P hClosed ?_
  intro F
  change ⟪Y,rankThreeSobolevJet n t F⟫_ℝ = ⟪V,rankThreeVolumeValue ht (rankThreeSobolevJet n t F)⟫_ℝ
  rw [rankThreeVolumeValue_smooth ht,hY]

end YauGap.Geometry
