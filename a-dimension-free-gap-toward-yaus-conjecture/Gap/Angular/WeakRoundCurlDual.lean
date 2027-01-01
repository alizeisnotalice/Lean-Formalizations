module

public import Gap.Angular.WeakRoundCurl
public import Gap.Selection.DenseHilbertDual

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

def curlOfTensorOnSmoothTests (hn : 0 < n) (W : smoothTensorLTwoSpace n) :
    SmoothRankThreeFields n →ₗ[ℝ] ℝ where
  toFun V := curlAgainstSmooth hn (smoothRankThree V) W
  map_add' := by
    intro U V
    let f := curlAgainstSmooth hn (smoothRankThree (U+V))
    let g := curlAgainstSmooth hn (smoothRankThree U)
    let h := curlAgainstSmooth hn (smoothRankThree V)
    let S : Set (smoothTensorLTwoSpace n) := {Z | f Z=g Z+h Z}
    have hS : IsClosed S := isClosed_eq f.continuous (g.continuous.add h.continuous)
    have hR : Set.range (smoothTensorLTwo n) ⊆ S := by
      rintro _ ⟨Z,rfl⟩
      change f (smoothTensorLTwo n Z) = g (smoothTensorLTwo n Z)+h (smoothTensorLTwo n Z)
      unfold f g h
      simp only [curlAgainstSmooth_eq]
      exact (rankThreeCurlPairLinear (smoothSymTangent Z).1).map_add U V
    exact closure_minimal hR hS (smoothTensorLTwo_dense n W)
  map_smul' := by
    intro a V
    let f := curlAgainstSmooth hn (smoothRankThree (a • V))
    let g := curlAgainstSmooth hn (smoothRankThree V)
    let S : Set (smoothTensorLTwoSpace n) := {Z | f Z=a*g Z}
    have hS : IsClosed S := isClosed_eq f.continuous (g.continuous.const_mul _)
    have hR : Set.range (smoothTensorLTwo n) ⊆ S := by
      rintro _ ⟨Z,rfl⟩
      change f (smoothTensorLTwo n Z) = a*g (smoothTensorLTwo n Z)
      unfold f g
      simp only [curlAgainstSmooth_eq]
      exact (rankThreeCurlPairLinear (smoothSymTangent Z).1).map_smul a V
    exact closure_minimal hR hS (smoothTensorLTwo_dense n W)

/-- The genuine weak physical tensor curl in the scaled rank-three
negative Sobolev space, where the dual is represented by its Riesz vector. -/
theorem round_weak_curl_exists (hn : 0 < n) (W : smoothTensorLTwoSpace n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ∃ Z : rankThreeSobolevSpace n t, ‖Z‖ ≤ 3*‖W‖ ∧
      ∀ F, ⟪rankThreeSobolevJet n t F,Z⟫_ℝ = curlOfTensorOnSmoothTests hn W F := by
  apply exists_hilbert_test_of_linear_bound (rankThreeSobolevJet n t) (curlOfTensorOnSmoothTests hn W) (by positivity)
  intro F
  rw [rankThreeSobolevJet_norm ht.le]
  exact (curlAgainstSmooth_bound hn (smoothRankThree F) W ht ht₁).trans_eq (by ring)

def roundWeakCurl (hn : 0 < n) (W : smoothTensorLTwoSpace n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) : rankThreeSobolevSpace n t :=
  (round_weak_curl_exists hn W ht ht₁).choose

theorem roundWeakCurl_norm (hn : 0 < n) (W : smoothTensorLTwoSpace n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ‖roundWeakCurl hn W ht ht₁‖ ≤ 3*‖W‖ :=
  (round_weak_curl_exists hn W ht ht₁).choose_spec.1

theorem roundWeakCurl_eq (hn : 0 < n) (W : smoothTensorLTwoSpace n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (F : SmoothRankThreeFields n) :
    ⟪rankThreeSobolevJet n t F,roundWeakCurl hn W ht ht₁⟫_ℝ =
      curlAgainstSmooth hn (smoothRankThree F) W :=
  (round_weak_curl_exists hn W ht ht₁).choose_spec.2 F

theorem roundWeakCurl_smooth (hn : 0 < n) (W : SmoothSymTangentTensorFields n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (F : SmoothRankThreeFields n) :
    ⟪rankThreeSobolevJet n t F,roundWeakCurl hn (smoothTensorLTwo n W) ht ht₁⟫_ℝ =
      roundRankThreePair n F.val (roundCurlRankThree W.val) := by
  rw [roundWeakCurl_eq,curlAgainstSmooth_eq]

end YauGap.Geometry
