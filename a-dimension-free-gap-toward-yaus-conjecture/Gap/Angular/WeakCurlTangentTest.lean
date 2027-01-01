module

public import Gap.Angular.WeakRoundCurlDual
public import Gap.Selection.RankThreeTangentDual

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving YauGap.Recovery

variable {n : ℕ}

/-- Projecting the test to its three tangential slots preserves the
pointwise pairing with a tensor already tangent in each slot. -/
theorem rankThreeTangentProject_pair_right (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (U : RankThree n) {V : RankThree n}
    (hV : (∀ a b, rankThreePair V x a b = 0) ∧
      (∀ a b, rankThreePair V a x b = 0) ∧ ∀ a b, rankThreePair V a b x = 0) :
    ⟪rankThreePullback (proj x) U,V⟫_ℝ = ⟪U,V⟫_ℝ := by
  let X := rankThreePullback (proj x) U-U
  obtain ⟨b,e,h₀,h₁⟩ := exists_round_adapted_basis hn hx
  have hP₁ (i : Fin (n+1)) : proj x (e i.succ) = e i.succ := by
    have hOrth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property
    rw [h₁,proj_apply,hOrth,zero_smul,smul_zero,sub_zero]
  have h₁V (j k : Fin (n+2)) : rankThreePair V (e 0) (e j) (e k) = 0 := by
    rw [h₀,← rankThreeForm_apply,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
    change (Real.sqrt n)⁻¹ • rankThreePair V x (e j) (e k) = 0
    rw [hV.1,smul_zero]
  have h₂V (i k : Fin (n+2)) : rankThreePair V (e i) (e 0) (e k) = 0 := by
    rw [h₀,← rankThreeForm_apply,map_smul,LinearMap.smul_apply]
    change (Real.sqrt n)⁻¹ • rankThreePair V (e i) x (e k) = 0
    rw [hV.2.1,smul_zero]
  have h₃V (i j : Fin (n+2)) : rankThreePair V (e i) (e j) (e 0) = 0 := by
    rw [h₀,← rankThreeForm_apply,map_smul]
    change (Real.sqrt n)⁻¹ • rankThreePair V (e i) (e j) x = 0
    rw [hV.2.2,smul_zero]
  have hX (i j k : Fin (n+1)) : rankThreePair X (e i.succ) (e j.succ) (e k.succ) = 0 := by
    obtain ⟨L,hL⟩ := rankThreePair_linear_const (e i.succ) (e j.succ) (e k.succ)
    unfold X
    rw [← hL,map_sub,hL,hL,rankThreePair_pullback,hP₁,hP₁,hP₁,sub_self]
  have hsum : ‖X+V‖^2 = ‖X‖^2+‖V‖^2 := by
    simp only [rankThreeSq_eq_basis _ e e e,← Finset.sum_add_distrib,rankThreePair_add]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    cases i using Fin.cases
    · rw [h₁V,add_zero,zero_pow two_ne_zero,add_zero]
    · cases j using Fin.cases
      · rw [h₂V,add_zero,zero_pow two_ne_zero,add_zero]
      · cases k using Fin.cases
        · rw [h₃V,add_zero,zero_pow two_ne_zero,add_zero]
        · rw [hX,zero_add,zero_pow two_ne_zero,zero_add]
  rw [norm_add_sq_real] at hsum
  have hz : ⟪X,V⟫_ℝ = 0 := by linarith only [hsum]
  dsimp only [X] at hz
  rw [inner_sub_left,sub_eq_zero] at hz
  exact hz

theorem weakCurl_tangent_test (hn : 0 < n) {F : Amb n → RankThree n}
    (hF : ContDiff ℝ ∞ F) (P : smoothTensorLTwoSpace n) :
    curlAgainstSmooth hn (rankThreeTangentProject_smooth hF) P = curlAgainstSmooth hn hF P := by
  let f := curlAgainstSmooth hn (rankThreeTangentProject_smooth hF)
  let g := curlAgainstSmooth hn hF
  let S := {Q : smoothTensorLTwoSpace n | f Q = g Q}
  have hS : IsClosed S := isClosed_eq f.continuous g.continuous
  have hR : Set.range (smoothTensorLTwo n) ⊆ S := by
    rintro _ ⟨W,rfl⟩
    change f (smoothTensorLTwo n W) = g (smoothTensorLTwo n W)
    unfold f g
    rw [curlAgainstSmooth_eq,curlAgainstSmooth_eq]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    exact rankThreeTangentProject_pair_right hn hx (F x) (roundCurlRankThree_tangent hn W.val x hx)
  exact closure_minimal hR hS (smoothTensorLTwo_dense n P)

theorem tangentRankThree_project_jet_contraction (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (F : SmoothRankThreeFields n) :
    ‖rankThreeSobolevJet n t (tangentRankThreeForget n (smoothRankThreeTangentProject hn F))‖ ≤
      ‖rankThreeSobolevJet n t F‖ := by
  let G := tangentRankThreeForget n (smoothRankThreeTangentProject hn F)
  change ‖rankThreeScaledFullJetLp t G‖ ≤ ‖rankThreeScaledFullJetLp t F‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [hilbert_Lp_normSq,hilbert_Lp_normSq]
  apply integral_mono_ae ((Lp.memLp (rankThreeScaledFullJetLp t G)).integrable_norm_pow (by norm_num))
    ((Lp.memLp (rankThreeScaledFullJetLp t F)).integrable_norm_pow (by norm_num))
  filter_upwards [round_support n,rankThreeScaledFullJetLp_ae t G,rankThreeScaledFullJetLp_ae t F] with x hx hG hF
  change ‖(rankThreeScaledFullJetLp t G : Lp _ 2 (round n)) x‖^2 ≤
    ‖(rankThreeScaledFullJetLp t F : Lp _ 2 (round n)) x‖^2
  rw [hG,hF]
  exact rankThreeTangentProject_scaledJet_contract hn (smoothRankThree F) ht hx (fun _ ↦ 1)

end YauGap.Geometry
