module

public import Gap.Geometry.WeakCurlAdjointJet

/-! # A bounded curl adjoint acting on the actual closed Hilbert jet space -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def curlTestJetLpLinear (n : ℕ) :
    SmoothSymTangentTensorFields n →ₗ[ℝ] Lp (RankThreeValueJet n) 2 (round n) where
  toFun := curlTestJetLp
  map_add' U W := by
    apply Lp.ext
    filter_upwards [curlTestJetLp_ae U,curlTestJetLp_ae W,curlTestJetLp_ae (U+W),
      Lp.coeFn_add (curlTestJetLp U) (curlTestJetLp W)] with x hu hw ha ha'
    change (curlTestJetLp (U+W)) x = ((curlTestJetLp U)+(curlTestJetLp W)) x
    rw [ha,ha']
    change _ = (curlTestJetLp U) x+(curlTestJetLp W) x
    rw [hu,hw]
    change WithLp.toLp 2 (roundCurlRankThree (U.val+W.val) x,(0 : RankThreeLieJetSpace n)) = _
    rw [roundCurlRankThree_add_fields (smoothSymTangent U).1 (smoothSymTangent W).1]
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (by simp [curlTestJetField])
  map_smul' a U := by
    apply Lp.ext
    filter_upwards [curlTestJetLp_ae U,curlTestJetLp_ae (a • U),
      Lp.coeFn_smul a (curlTestJetLp U)] with x hu ha ha'
    change (curlTestJetLp (a • U)) x = (a • curlTestJetLp U) x
    rw [ha,ha']
    change _ = a • (curlTestJetLp U) x
    rw [hu]
    change WithLp.toLp 2 (roundCurlRankThree (a • U.val) x,(0 : RankThreeLieJetSpace n)) = _
    rw [roundCurlRankThree_smul_field]
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (by simp [curlTestJetField])

def rankThreeWeakCurlPairLinear (J : Lp (RankThreeValueJet n) 2 (round n)) :
    SmoothSymTangentTensorFields n →ₗ[ℝ] ℝ :=
  ((innerSL ℝ J).toLinearMap).comp (curlTestJetLpLinear n)

set_option maxHeartbeats 650000 in
theorem exists_rankThreeWeakCurlAdjoint (hn : 0 < n) (J : rankThreeRoundH1JetClosure n) :
    ∃ Z : smoothTensorLTwoSpace n, ‖Z‖ ≤ 3*‖J‖ ∧
      ∀ W, ⟪Z,smoothTensorLTwo n W⟫_ℝ = ⟪(J : Lp (RankThreeValueJet n) 2 (round n)),curlTestJetLp W⟫_ℝ := by
  let : CompleteSpace (smoothTensorLTwoSpace n) := (smoothTensorLTwoSpace_closed n).completeSpace_coe
  obtain ⟨Z,hZ,hEq⟩ := exists_hilbert_test_of_linear_bound (D := SmoothSymTangentTensorFields n)
    (H := smoothTensorLTwoSpace n) (smoothTensorLTwo n)
    (rankThreeWeakCurlPairLinear (n := n) J.val) (by positivity : 0 ≤ 3*‖J‖)
    (fun W => rankThreeWeakCurlPair_bound hn J.val J.property W)
  exact ⟨Z,hZ,fun W => (real_inner_comm _ _).trans (hEq W)⟩

def rankThreeWeakCurlAdjoint (hn : 0 < n) (J : rankThreeRoundH1JetClosure n) : smoothTensorLTwoSpace n :=
  (exists_rankThreeWeakCurlAdjoint hn J).choose

theorem rankThreeWeakCurlAdjoint_bound (hn : 0 < n) (J : rankThreeRoundH1JetClosure n) :
    ‖rankThreeWeakCurlAdjoint hn J‖ ≤ 3*‖J‖ :=
  (exists_rankThreeWeakCurlAdjoint hn J).choose_spec.1

theorem rankThreeWeakCurlAdjoint_pair (hn : 0 < n) (J : rankThreeRoundH1JetClosure n)
    (W : SmoothSymTangentTensorFields n) :
    ⟪rankThreeWeakCurlAdjoint hn J,smoothTensorLTwo n W⟫_ℝ =
      ⟪(J : Lp (RankThreeValueJet n) 2 (round n)),curlTestJetLp W⟫_ℝ :=
  (exists_rankThreeWeakCurlAdjoint hn J).choose_spec.2 W

theorem smoothTensorLTwo_ext_inner {U V : smoothTensorLTwoSpace n}
    (hEq : ∀ W, ⟪U,smoothTensorLTwo n W⟫_ℝ = ⟪V,smoothTensorLTwo n W⟫_ℝ) : U = V := by
  apply ext_inner_right ℝ
  intro Z
  have hClosed : IsClosed {W : smoothTensorLTwoSpace n | ⟪U,W⟫_ℝ = ⟪V,W⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  exact closure_minimal (Set.range_subset_iff.mpr hEq) hClosed ((smoothTensorLTwo_dense n) Z)

def rankThreeWeakCurlAdjointLinear (hn : 0 < n) :
    rankThreeRoundH1JetClosure n →ₗ[ℝ] smoothTensorLTwoSpace n where
  toFun := rankThreeWeakCurlAdjoint hn
  map_add' U V := by
    apply smoothTensorLTwo_ext_inner
    intro W
    rw [rankThreeWeakCurlAdjoint_pair,inner_add_left,rankThreeWeakCurlAdjoint_pair,rankThreeWeakCurlAdjoint_pair]
    exact inner_add_left _ _ _
  map_smul' a U := by
    apply smoothTensorLTwo_ext_inner
    intro W
    rw [rankThreeWeakCurlAdjoint_pair,real_inner_smul_left,rankThreeWeakCurlAdjoint_pair]
    exact real_inner_smul_left _ _ _

def rankThreeWeakCurlAdjointCLM (hn : 0 < n) :
    rankThreeRoundH1JetClosure n →L[ℝ] smoothTensorLTwoSpace n :=
  (rankThreeWeakCurlAdjointLinear hn).mkContinuous 3 (rankThreeWeakCurlAdjoint_bound hn)

end YauGap.Geometry
