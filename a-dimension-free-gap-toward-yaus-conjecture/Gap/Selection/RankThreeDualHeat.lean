module

public import Gap.Selection.RankThreeDaviesNorm
public import Gap.Geometry.RankThreeHeatAdjoint

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

/-- A bound for the genuine volume dual norm on smooth tensor tests. -/
def RankThreeDualBound (t : ℝ) (F : Amb n → RankThree n) (N : ℝ) : Prop :=
  ∀ V : Amb n → RankThree n, ContDiff ℝ ∞ V →
    |roundRankThreePair n F V| ≤ N*rankThreeRoundH1 t V

theorem exponentialRankThree_neg_cancel (φ : Amb n → ℝ) (F : Amb n → RankThree n) :
    exponentialRankThree φ (exponentialRankThree (fun x => -φ x) F) = F := by
  funext x
  change Real.exp (φ x) • (Real.exp (-φ x) • F x) = _
  rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem exponentialRankThree_cancel_neg (φ : Amb n → ℝ) (F : Amb n → RankThree n) :
    exponentialRankThree (fun x => -φ x) (exponentialRankThree φ F) = F := by
  funext x
  change Real.exp (-φ x) • (Real.exp (φ x) • F x) = _
  rw [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

theorem roundRankThreePair_exp_move (φ : Amb n → ℝ) (F V : Amb n → RankThree n) :
    roundRankThreePair n (exponentialRankThree φ F) V =
      roundRankThreePair n F (exponentialRankThree φ V) := by
  unfold roundRankThreePair
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪exponentialRankThree φ F x,V x⟫_ℝ =
      ⟪F x,exponentialRankThree φ V x⟫_ℝ
    rw [exponentialRankThree,exponentialRankThree,real_inner_smul_left,real_inner_smul_right]

theorem rankThreeRoundL2_sq (F : Amb n → RankThree n) :
    (rankThreeRoundL2 F)^2 = roundRankThreePair n F F := by
  unfold rankThreeRoundL2 roundRankThreePair
  have h : 0 ≤ ∫ x,‖F x‖^2 ∂round n := integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.sq_sqrt h]
  simp only [real_inner_self_eq_norm_sq]

theorem roundRankThreePair_abs_le (F G : Amb n → RankThree n) (hF : Continuous F) (hG : Continuous G) :
    |roundRankThreePair n F G| ≤ rankThreeRoundL2 F*rankThreeRoundL2 G := by
  exact integral_inner_abs_le_norm_factors
    ((Smoothing.round_param n).integrable (hF.norm.pow 2))
    ((Smoothing.round_param n).integrable (hG.norm.pow 2))

theorem rankThreeHeat_weighted_dual_to_mass (hn : 0 < n)
    {F : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t N : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t) (hN : 0 ≤ N)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ)
    (hDual : RankThreeDualBound t (exponentialRankThree (fun x => -φ x) F) N) :
    rankThreeRoundL2 (exponentialRankThree (fun x => -φ x) (rankThreeRotationHeat hn (Real.toNNReal l) F)) ≤
      Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)*N := by
  let Y := exponentialRankThree (fun x => -φ x) (rankThreeRotationHeat hn (Real.toNNReal l) F)
  let X := exponentialRankThree (fun x => -φ x) Y
  let W := exponentialRankThree φ (rankThreeRotationHeat hn (Real.toNNReal l) X)
  let K := Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)
  have hK : 0 ≤ K := by unfold K; positivity
  have hY : ContDiff ℝ ∞ Y := exponentialRankThree_smooth hφ.neg (rankThreeRotationHeat_contDiff hn _ hF)
  have hX : ContDiff ℝ ∞ X := exponentialRankThree_smooth hφ.neg hY
  have hW : ContDiff ℝ ∞ W := exponentialRankThree_smooth hφ (rankThreeRotationHeat_contDiff hn _ hX)
  have hBound := rankThreeRoundH1_weighted_heat hn hX hφ hΛ hl ht hφG
  change rankThreeRoundH1 t W ≤ K * rankThreeRoundL2 (exponentialRankThree φ X) at hBound
  rw [show exponentialRankThree φ X = Y from exponentialRankThree_neg_cancel φ Y] at hBound
  have hp : (rankThreeRoundL2 Y)^2 = roundRankThreePair n (exponentialRankThree (fun x => -φ x) F) W := by
    rw [rankThreeRoundL2_sq]
    calc
      roundRankThreePair n Y Y =
          roundRankThreePair n (rankThreeRotationHeat hn (Real.toNNReal l) F) X := roundRankThreePair_exp_move _ _ _
      _ = roundRankThreePair n F (rankThreeRotationHeat hn (Real.toNNReal l) X) := by
        exact (roundRankThreePair_heat_selfAdjoint hn _ hF hX).symm
      _ = _ := by
        rw [roundRankThreePair_exp_move,show exponentialRankThree (fun x => -φ x) W =
          rankThreeRotationHeat hn (Real.toNNReal l) X from exponentialRankThree_cancel_neg φ _]
  have h := (le_abs_self (roundRankThreePair n (exponentialRankThree (fun x => -φ x) F) W)).trans
    ((hDual W hW).trans (mul_le_mul_of_nonneg_left hBound hN))
  rw [← hp] at h
  change rankThreeRoundL2 Y ≤ K*N
  by_cases hY₀ : rankThreeRoundL2 Y = 0
  · rw [hY₀]
    exact mul_nonneg hK hN
  have hPos := lt_of_le_of_ne (rankThreeRoundL2_nonneg Y) (Ne.symm hY₀)
  apply le_of_mul_le_mul_right _ hPos
  calc
    _ = (rankThreeRoundL2 Y)^2 := (pow_two _).symm
    _ ≤ N*(K*rankThreeRoundL2 Y) := h
    _ = _ := by ring

end YauGap.Selection
