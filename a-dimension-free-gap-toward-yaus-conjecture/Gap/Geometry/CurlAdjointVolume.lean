module

public import Gap.Geometry.RankThreePrimitiveCasimir
public import Gap.Geometry.CurlHeatUpper
public import Gap.Selection.PotentialPairing

/-! # Uniform volume bound for the adjoint of physical tensor curl -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Selection
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

theorem rankThreeHeat_normSq_mono (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal t) V x‖^2 ∂round n) ≤
      ∫ x, ‖rankThreeRotationHeat hn (Real.toNNReal s) V x‖^2 ∂round n := by
  let Q := fun r : ℝ => rankThreeRotationHeat hn (Real.toNNReal r) V
  let W := Q s
  have hW : ContDiff ℝ ∞ W := rankThreeRotationHeat_contDiff hn _ hV
  have hr : 0 ≤ t-s := sub_nonneg.mpr hst
  have h := rankThreeHeat_energy_dissipation hn hW hr
  have he : rankThreeRotationHeat hn (Real.toNNReal (t-s)) W = Q t := by
    funext x
    rw [← rankThreeRotationHeat_semigroup hn _ _ hV,← Real.toNNReal_add hs hr]
    rw [show s+(t-s)=t by ring]
  dsimp only at h
  rw [he] at h
  have hN : 0 ≤ ∫ r in 0..(t-s), ∫ x, rankThreeLieEnergy
      (rankThreeRotationHeat hn (Real.toNNReal r) W) x ∂round n := by
    apply intervalIntegral.integral_nonneg hr
    intro r _
    apply integral_nonneg
    intro x
    unfold rankThreeLieEnergy
    positivity
  change (∫ x, ‖W x‖^2 ∂round n) - (∫ x, ‖Q t x‖^2 ∂round n) =
        2*(∫ r in 0..(t-s), ∫ x, rankThreeLieEnergy
          (rankThreeRotationHeat hn (Real.toNNReal r) W) x ∂round n) at h
  change (∫ x, ‖Q t x‖^2 ∂round n) ≤ ∫ x, ‖W x‖^2 ∂round n
  linarith only [h,hN]

set_option maxHeartbeats 750000 in
theorem round_curl_pair_volume_bound (hn : 0 < n) {F : Amb n → RankThree n} {W : Amb n → End n}
    (hF : ContDiff ℝ ∞ F) (hW : ContDiff ℝ ∞ W)
    (hT : TangentRoundTensor W)
    (hS : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ) :
    |roundRankThreePair n F (roundCurlRankThree W)| ≤
      (Real.sqrt (∫ x, ‖F x‖^2 ∂round n) + 2*Real.sqrt (∫ x, rankThreeLieEnergy F x ∂round n)) *
        Real.sqrt (∫ x, hsSq (W x) ∂round n) := by
  let R := roundCurlRankThree W
  let Q := fun r : ℝ => rankThreeRotationHeat hn (Real.toNNReal r) R
  let Y := rankThreeHeatPrimitive hn (1/2) R
  let B := ∫ x, hsSq (W x) ∂round n
  let M := ∫ x, ‖F x‖^2 ∂round n
  let E := ∫ x, rankThreeLieEnergy F x ∂round n
  have hR : ContDiff ℝ ∞ R := roundCurlRankThree_contDiff hW
  have hY : ContDiff ℝ ∞ Y := rankThreeHeatPrimitive_contDiff hn (by norm_num) hR
  have hP := rankThreeHeatPrimitive_casimirPair hn (by norm_num : 0 ≤ (1/2 : ℝ)) hR hF
  rw [show (2 : ℝ)*(1/2)=1 by norm_num] at hP
  change roundRankThreePair n (rankThreeCasimir Y) F =
    1/2*(roundRankThreePair n (Q 1) F-roundRankThreePair n R F) at hP
  have hE : (∫ x, rankThreeLieEnergy Y x ∂round n) ≤ B := by
    have h := rankThreeHeatPrimitive_energy hn (by norm_num : 0 ≤ (1/2 : ℝ)) hR
    have h' := round_tensor_curl_heat_integrated_upper hn hW hT hS (by norm_num : 0 ≤ (1/2 : ℝ))
    change (∫ x, rankThreeLieEnergy Y x ∂round n) ≤ (1/2)*∫ r in 0..(1/2 : ℝ), ∫ x, ‖Q r x‖^2 ∂round n at h
    change (∫ r in 0..(1/2 : ℝ), ∫ x, ‖Q r x‖^2 ∂round n) ≤ B at h'
    have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
    linarith only [h,h',hB]
  have hEnd : (∫ x, ‖Q 1 x‖^2 ∂round n) ≤ B := by
    let q : ℝ × Amb n → RankThree n := fun p => Q p.1 p.2
    have hq : Continuous q := rankThreeRotationHeat_joint_continuous hn hR
    have hi : IntervalIntegrable (fun r => ∫ x, ‖Q r x‖^2 ∂round n) volume 0 1 :=
      jointIntervalIntegrable_round_time (by norm_num) ((hq.comp continuous_swap).norm.pow 2)
    have hm := intervalIntegral.integral_mono_on (by norm_num : 0 ≤ (1 : ℝ))
      (intervalIntegrable_const (c := (∫ x, ‖Q 1 x‖^2 ∂round n))) hi
      (fun r hr => rankThreeHeat_normSq_mono hn hR hr.1 hr.2)
    simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hm
    exact hm.trans (round_tensor_curl_heat_integrated_upper hn hW hT hS (by norm_num : 0 ≤ (1 : ℝ)))
  have h₁ : |roundRankThreePair n (Q 1) F| ≤ Real.sqrt B*Real.sqrt M :=
    (integral_inner_abs_le_norm_factors
      (round_integrable_of_continuous ((rankThreeRotationHeat_contDiff hn _ hR).continuous.norm.pow 2))
      (round_integrable_of_continuous (hF.continuous.norm.pow 2))).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEnd) (Real.sqrt_nonneg _))
  have h₂ : |roundRankThreePair n (rankThreeCasimir Y) F| ≤ Real.sqrt B*Real.sqrt E :=
    (round_rankThree_casimir_pair_abs hn hY hF).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _))
  rw [roundRankThreePair_comm F R]
  change |roundRankThreePair n R F| ≤ _
  have he : roundRankThreePair n R F = roundRankThreePair n (Q 1) F -
      2*roundRankThreePair n (rankThreeCasimir Y) F := by linarith only [hP]
  rw [he]
  calc
    _ ≤ |roundRankThreePair n (Q 1) F| + 2*|roundRankThreePair n (rankThreeCasimir Y) F| := by
      refine (abs_sub (roundRankThreePair n (Q 1) F)
        (2*roundRankThreePair n (rankThreeCasimir Y) F)).trans_eq ?_
      rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ Real.sqrt B*Real.sqrt M + 2*(Real.sqrt B*Real.sqrt E) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = _ := by change _ = (Real.sqrt M+2*Real.sqrt E)*Real.sqrt B; ring

end YauGap.Geometry
