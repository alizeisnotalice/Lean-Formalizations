module

public import Gap.Geometry.RankThreePhysicalPrimitive
public import Gap.Selection.RankOneWeakSource

/-! # The vector heat pairing through the actual weak tangent-vector dual -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.RankOne
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

def embeddedVectorLp (n : ℕ) : Lp (Amb n) 2 (round n) →L[ℝ] Lp (RankThree n) 2 (round n) :=
  (embed n).toContinuousLinearMap.compLpL 2 (round n)

theorem embeddedVectorLp_ae (U : Lp (Amb n) 2 (round n)) :
    embeddedVectorLp n U =ᵐ[round n] fun x => embed n (U x) :=
  (embed n).toContinuousLinearMap.coeFn_compLpL U

theorem angularVectorPair_eq_rankThree (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ]
    (U V : Lp (Amb n) 2 (round n)) :
    angularVectorPair μ U V = angularRankThreePair μ (embeddedVectorLp n U) (embeddedVectorLp n V) := by
  unfold angularVectorPair angularRankThreePair
  rw [weakRotationVolumePair_eq _ _ _ _ (ae_eq_refl U) (ae_eq_refl V),
    weakRotationVolumePair_eq _ _ _ _ (embeddedVectorLp_ae U) (embeddedVectorLp_ae V)]
  apply integral_congr_ae
  refine ae_of_all _ fun g => integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪U x,(star g : End n) (V ((g : End n) x))⟫_ℝ =
    ⟪embed n (U x),rankThreePullback (g : End n) (embed n (V ((g : End n) x)))⟫_ℝ
  rw [YauGap.RankOne.pullback,LinearIsometry.inner_map_map]

theorem embeddedVectorLp_pair (hn : 0 < n) (U : Lp (Amb n) 2 (round n))
    (hUT : ∀ᵐ x ∂round n, ⟪U x,x⟫_ℝ = 0) (F : SmoothRankThreeFields n) :
    ⟪embeddedVectorLp n U,smoothVolumeL2 F⟫_ℝ = ∫ x,⟪U x,(tangentReduce hn F).val x⟫_ℝ ∂round n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embeddedVectorLp_ae U,smoothVolumeL2_ae F,hUT] with x hU hF hx
  rw [hU,hF,← reduce_pair]
  change ⟪U x,reduce n (F.val x)⟫_ℝ = ⟪U x,proj x (reduce n (F.val x))⟫_ℝ
  have hp : proj x (U x) = U x := tangent_eq (Y := U) hx
  rw [← proj_inner_swap,hp]

theorem angularVectorPair_dual_primitive (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (U V : Lp (Amb n) 2 (round n)) (X Y : rankThreeSobolevSpace n t)
    (hUT : ∀ᵐ x ∂round n, ⟪U x,x⟫_ℝ = 0) (hVT : ∀ᵐ x ∂round n, ⟪V x,x⟫_ℝ = 0)
    (hXT : IsWeakVector hn X) (hYT : IsWeakVector hn Y)
    (hX : ∀ F : SmoothTangent n, ⟪X,rankThreeSobolevJet n t (smoothEmbed n F)⟫_ℝ =
      ∫ x,⟪U x,F.val x⟫_ℝ ∂round n)
    (hY : ∀ F : SmoothTangent n, ⟪Y,rankThreeSobolevJet n t (smoothEmbed n F)⟫_ℝ =
      ∫ x,⟪V x,F.val x⟫_ℝ ∂round n) :
    angularVectorPair (rotationTimeMixture hn 0 L) U V = ⟪Y,rankThreeDistributionPrimitive hn ht hL X⟫_ℝ := by
  rw [angularVectorPair_eq_rankThree]
  apply angularRankThreePair_dual_primitive hn ht hL
  · intro F
    rw [embeddedVectorLp_pair hn U hUT F,hXT F]
    exact hX (tangentReduce hn F)
  · intro F
    rw [embeddedVectorLp_pair hn V hVT F,hYT F]
    exact hY (tangentReduce hn F)

end YauGap.Geometry
