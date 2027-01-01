module

public import Gap.Paper.FixedRankDualHeat

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankHeat_weighted_dual_pair (hn : 0 < n)
    {F G : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t N₁ N₂ : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ)
    (hDualF : FixedRankDualBound t (exponentialFixedRank (fun x => -φ x) F) N₁)
    (hDualG : FixedRankDualBound t (exponentialFixedRank φ G) N₂) :
    |roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G)| ≤
      (t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l)*N₁*N₂ := by
  let r := l/2
  let U := fixedRankRotationHeat hn (Real.toNNReal r) F
  let V := fixedRankRotationHeat hn (Real.toNNReal r) G
  let X := exponentialFixedRank (fun x => -φ x) U
  let Y := exponentialFixedRank φ V
  let K := Real.sqrt (t⁻¹+2/r+2*Λ^2)*Real.exp (2*Λ^2*r)
  have hr : 0 < r := half_pos hl
  have hSmoothX : ContDiff ℝ ∞ X := exponentialFixedRank_smooth hφ.neg (fixedRankRotationHeat_contDiff hn _ hF)
  have hSmoothY : ContDiff ℝ ∞ Y := exponentialFixedRank_smooth hφ (fixedRankRotationHeat_contDiff hn _ hG)
  have hN₁ : fixedRankRoundL2 X ≤ K*N₁ :=
    fixedRankHeat_weighted_dual_to_mass hn hF hφ hΛ hr ht h₁ hφG hDualF
  have hNeg : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS (fun y => -φ y) x‖ ≤ Λ := by
    intro x hx
    have hEq : gradS (fun y => -φ y) x = -gradS φ x := by
      have hD : fderiv ℝ (fun y => -φ y) x = -fderiv ℝ φ x := fderiv_neg (f := φ) (x := x)
      unfold gradS gradient
      rw [hD,map_neg,map_neg]
    rw [hEq,norm_neg]
    exact hφG x hx
  have hN₂ : fixedRankRoundL2 Y ≤ K*N₂ := by
    have he : (fun x : Amb n => -(-φ x)) = φ := funext fun x => neg_neg _
    simpa only [he] using fixedRankHeat_weighted_dual_to_mass hn hG hφ.neg hΛ hr ht h₂ hNeg
      (by simpa only [he] using hDualG)
  have hId : roundFixedRankPair n X Y = roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G) := by
    change roundFixedRankPair n (exponentialFixedRank (fun x => -φ x) U) Y = _
    rw [roundFixedRankPair_exp_move,show exponentialFixedRank (fun x => -φ x) Y = V from exponentialFixedRank_cancel_neg φ V]
    have hSelf := roundFixedRankPair_heat_selfAdjoint hn (Real.toNNReal r) hF
      ((fixedRankRotationHeat_contDiff hn (Real.toNNReal r) hG))
    change _ = roundFixedRankPair n _ (fixedRankRotationHeat hn (Real.toNNReal l) _) 
    rw [← hSelf]
    have hSemi : fixedRankRotationHeat hn (Real.toNNReal r) V = fixedRankRotationHeat hn (Real.toNNReal l) G := by
      funext x
      have he := fixedRankRotationHeat_semigroup hn (Real.toNNReal r) (Real.toNNReal r) hG x
      rw [← Real.toNNReal_add hr.le hr.le,show r+r = l by unfold r; ring] at he
      exact he.symm
    rw [hSemi]
  have hK : 0 ≤ K := by unfold K; positivity
  rw [← hId]
  calc
    _ ≤ fixedRankRoundL2 X*fixedRankRoundL2 Y := roundFixedRankPair_abs_le X Y hSmoothX.continuous hSmoothY.continuous
    _ ≤ (K*N₁)*(K*N₂) := mul_le_mul hN₁ hN₂ (fixedRankRoundL2_nonneg Y) (mul_nonneg hK h₁)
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
