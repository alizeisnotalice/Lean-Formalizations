module

public import Gap.Selection.RankThreeDualHeat

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

theorem rankThreeHeat_weighted_dual_pair (hn : 0 < n)
    {F G : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t N₁ N₂ : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ)
    (hDualF : RankThreeDualBound t (exponentialRankThree (fun x => -φ x) F) N₁)
    (hDualG : RankThreeDualBound t (exponentialRankThree φ G) N₂) :
    |roundRankThreePair n F (rankThreeRotationHeat hn (Real.toNNReal l) G)| ≤
      (t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l)*N₁*N₂ := by
  let r := l/2
  let U := rankThreeRotationHeat hn (Real.toNNReal r) F
  let V := rankThreeRotationHeat hn (Real.toNNReal r) G
  let X := exponentialRankThree (fun x => -φ x) U
  let Y := exponentialRankThree φ V
  let K := Real.sqrt (t⁻¹+2/r+2*Λ^2)*Real.exp (2*Λ^2*r)
  have hr : 0 < r := half_pos hl
  have hSmoothX : ContDiff ℝ ∞ X := exponentialRankThree_smooth hφ.neg (rankThreeRotationHeat_contDiff hn _ hF)
  have hSmoothY : ContDiff ℝ ∞ Y := exponentialRankThree_smooth hφ (rankThreeRotationHeat_contDiff hn _ hG)
  have hN₁ : rankThreeRoundL2 X ≤ K*N₁ :=
    rankThreeHeat_weighted_dual_to_mass hn hF hφ hΛ hr ht h₁ hφG hDualF
  have hNeg : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS (fun y => -φ y) x‖ ≤ Λ := by
    intro x hx
    have hEq : gradS (fun y => -φ y) x = -gradS φ x := by
      have hD : fderiv ℝ (fun y => -φ y) x = -fderiv ℝ φ x := fderiv_neg (f := φ) (x := x)
      unfold gradS gradient
      rw [hD,map_neg,map_neg]
    rw [hEq,norm_neg]
    exact hφG x hx
  have hN₂ : rankThreeRoundL2 Y ≤ K*N₂ := by
    have he : (fun x : Amb n => -(-φ x)) = φ := funext fun x => neg_neg _
    simpa only [he] using rankThreeHeat_weighted_dual_to_mass hn hG hφ.neg hΛ hr ht h₂ hNeg
      (by simpa only [he] using hDualG)
  have hId : roundRankThreePair n X Y = roundRankThreePair n F (rankThreeRotationHeat hn (Real.toNNReal l) G) := by
    change roundRankThreePair n (exponentialRankThree (fun x => -φ x) U) Y = _
    rw [roundRankThreePair_exp_move,show exponentialRankThree (fun x => -φ x) Y = V from exponentialRankThree_cancel_neg φ V]
    have hSelf := roundRankThreePair_heat_selfAdjoint hn (Real.toNNReal r) hF
      ((rankThreeRotationHeat_contDiff hn (Real.toNNReal r) hG))
    change _ = roundRankThreePair n _ (rankThreeRotationHeat hn (Real.toNNReal l) _) 
    rw [← hSelf]
    have hSemi : rankThreeRotationHeat hn (Real.toNNReal r) V = rankThreeRotationHeat hn (Real.toNNReal l) G := by
      funext x
      have he := rankThreeRotationHeat_semigroup hn (Real.toNNReal r) (Real.toNNReal r) hG x
      rw [← Real.toNNReal_add hr.le hr.le,show r+r = l by unfold r; ring] at he
      exact he.symm
    rw [hSemi]
  have hK : 0 ≤ K := by unfold K; positivity
  rw [← hId]
  calc
    _ ≤ rankThreeRoundL2 X*rankThreeRoundL2 Y := roundRankThreePair_abs_le X Y hSmoothX.continuous hSmoothY.continuous
    _ ≤ (K*N₁)*(K*N₂) := mul_le_mul hN₁ hN₂ (rankThreeRoundL2_nonneg Y) (mul_nonneg hK h₁)
    _ = _ := by
      have hK' : K^2 = (t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l) := by
        unfold K
        rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_natCast_mul]
        have h₀ : (2:ℕ)*(2*Λ^2*r) = 2*Λ^2*l := by push_cast; unfold r; ring
        rw [h₀]
        have h₁' : 2/r = 4/l := by unfold r; ring
        rw [h₁']
      rw [show (K*N₁)*(K*N₂) = K^2*N₁*N₂ by ring,hK']

end YauGap.Selection
