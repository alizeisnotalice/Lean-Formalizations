module

public import Gap.Paper.FixedRankDaviesNorm
public import Gap.Paper.FixedRankHeatAdjoint

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

/-- A bound for the genuine volume dual norm on smooth tensor tests. -/
def FixedRankDualBound (t : ℝ) (F : Amb n → FixedRank n rank) (N : ℝ) : Prop :=
  ∀ V : Amb n → FixedRank n rank, ContDiff ℝ ∞ V →
    |roundFixedRankPair n F V| ≤ N*fixedRankRoundH1 t V

theorem exponentialFixedRank_neg_cancel (φ : Amb n → ℝ) (F : Amb n → FixedRank n rank) :
    exponentialFixedRank φ (exponentialFixedRank (fun x => -φ x) F) = F := by
  funext x
  change Real.exp (φ x) • (Real.exp (-φ x) • F x) = _
  rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem exponentialFixedRank_cancel_neg (φ : Amb n → ℝ) (F : Amb n → FixedRank n rank) :
    exponentialFixedRank (fun x => -φ x) (exponentialFixedRank φ F) = F := by
  funext x
  change Real.exp (-φ x) • (Real.exp (φ x) • F x) = _
  rw [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

theorem roundFixedRankPair_exp_move (φ : Amb n → ℝ) (F V : Amb n → FixedRank n rank) :
    roundFixedRankPair n (exponentialFixedRank φ F) V =
      roundFixedRankPair n F (exponentialFixedRank φ V) := by
  unfold roundFixedRankPair
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪exponentialFixedRank φ F x,V x⟫_ℝ =
      ⟪F x,exponentialFixedRank φ V x⟫_ℝ
    rw [exponentialFixedRank,exponentialFixedRank,real_inner_smul_left,real_inner_smul_right]

theorem fixedRankRoundL2_sq (F : Amb n → FixedRank n rank) :
    (fixedRankRoundL2 F)^2 = roundFixedRankPair n F F := by
  unfold fixedRankRoundL2 roundFixedRankPair
  have h : 0 ≤ ∫ x,‖F x‖^2 ∂round n := integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.sq_sqrt h]
  simp only [real_inner_self_eq_norm_sq]

theorem roundFixedRankPair_abs_le (F G : Amb n → FixedRank n rank) (hF : Continuous F) (hG : Continuous G) :
    |roundFixedRankPair n F G| ≤ fixedRankRoundL2 F*fixedRankRoundL2 G := by
  exact integral_inner_abs_le_norm_factors
    ((Smoothing.round_param n).integrable (hF.norm.pow 2))
    ((Smoothing.round_param n).integrable (hG.norm.pow 2))

theorem fixedRankHeat_weighted_dual_to_mass (hn : 0 < n)
    {F : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t N : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t) (hN : 0 ≤ N)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ)
    (hDual : FixedRankDualBound t (exponentialFixedRank (fun x => -φ x) F) N) :
    fixedRankRoundL2 (exponentialFixedRank (fun x => -φ x) (fixedRankRotationHeat hn (Real.toNNReal l) F)) ≤
      Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)*N := by
  let Y := exponentialFixedRank (fun x => -φ x) (fixedRankRotationHeat hn (Real.toNNReal l) F)
  let X := exponentialFixedRank (fun x => -φ x) Y
  let W := exponentialFixedRank φ (fixedRankRotationHeat hn (Real.toNNReal l) X)
  let K := Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)
  have hK : 0 ≤ K := by unfold K; positivity
  have hY : ContDiff ℝ ∞ Y := exponentialFixedRank_smooth hφ.neg (fixedRankRotationHeat_contDiff hn _ hF)
  have hX : ContDiff ℝ ∞ X := exponentialFixedRank_smooth hφ.neg hY
  have hW : ContDiff ℝ ∞ W := exponentialFixedRank_smooth hφ (fixedRankRotationHeat_contDiff hn _ hX)
  have hBound := fixedRankRoundH1_weighted_heat hn hX hφ hΛ hl ht hφG
  change fixedRankRoundH1 t W ≤ K * fixedRankRoundL2 (exponentialFixedRank φ X) at hBound
  rw [show exponentialFixedRank φ X = Y from exponentialFixedRank_neg_cancel φ Y] at hBound
  have hp : (fixedRankRoundL2 Y)^2 = roundFixedRankPair n (exponentialFixedRank (fun x => -φ x) F) W := by
    rw [fixedRankRoundL2_sq]
    calc
      roundFixedRankPair n Y Y =
          roundFixedRankPair n (fixedRankRotationHeat hn (Real.toNNReal l) F) X := roundFixedRankPair_exp_move _ _ _
      _ = roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) X) := by
        exact (roundFixedRankPair_heat_selfAdjoint hn _ hF hX).symm
      _ = _ := by
        rw [roundFixedRankPair_exp_move,show exponentialFixedRank (fun x => -φ x) W =
          fixedRankRotationHeat hn (Real.toNNReal l) X from exponentialFixedRank_cancel_neg φ _]
  have h := (le_abs_self (roundFixedRankPair n (exponentialFixedRank (fun x => -φ x) F) W)).trans
    ((hDual W hW).trans (mul_le_mul_of_nonneg_left hBound hN))
  rw [← hp] at h
  change fixedRankRoundL2 Y ≤ K*N
  by_cases hY₀ : fixedRankRoundL2 Y = 0
  · rw [hY₀]
    exact mul_nonneg hK hN
  have hPos := lt_of_le_of_ne (fixedRankRoundL2_nonneg Y) (Ne.symm hY₀)
  apply le_of_mul_le_mul_right _ hPos
  calc
    _ = (fixedRankRoundL2 Y)^2 := (pow_two _).symm
    _ ≤ N*(K*fixedRankRoundL2 Y) := h
    _ = _ := by ring

end YauGap.Selection
