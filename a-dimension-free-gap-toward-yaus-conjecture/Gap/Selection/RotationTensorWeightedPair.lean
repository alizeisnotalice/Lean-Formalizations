module

public import Gap.Selection.RotationTensorDualHeat

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

theorem tensorHeat_weighted_dual_pair (hn : 0 < n)
    {F G : Amb n → End n} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t N₁ N₂ : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ)
    (hDualF : TensorDualBound t (exponentialTensor (fun x => -φ x) F) N₁)
    (hDualG : TensorDualBound t (exponentialTensor φ G) N₂) :
    |roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) G)| ≤
      (t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l)*N₁*N₂ := by
  let r := l/2
  let U := tensorRotationHeat hn (Real.toNNReal r) F
  let V := tensorRotationHeat hn (Real.toNNReal r) G
  let X := exponentialTensor (fun x => -φ x) U
  let Y := exponentialTensor φ V
  let K := Real.sqrt (t⁻¹+2/r+2*Λ^2)*Real.exp (2*Λ^2*r)
  have hr : 0 < r := half_pos hl
  have hSmoothX : ContDiff ℝ ∞ X := exponentialTensor_smooth hφ.neg (tensorRotationHeat_contDiff hn _ hF)
  have hSmoothY : ContDiff ℝ ∞ Y := exponentialTensor_smooth hφ (tensorRotationHeat_contDiff hn _ hG)
  have hN₁ : tensorRoundL2 X ≤ K*N₁ :=
    tensorHeat_weighted_dual_to_mass hn hF hφ hΛ hr ht h₁ hφG hDualF
  have hNeg : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS (fun y => -φ y) x‖ ≤ Λ := by
    intro x hx
    have hEq : gradS (fun y => -φ y) x = -gradS φ x := by
      have hD : fderiv ℝ (fun y => -φ y) x = -fderiv ℝ φ x := fderiv_neg (f := φ) (x := x)
      unfold gradS gradient
      rw [hD,map_neg,map_neg]
    rw [hEq,norm_neg]
    exact hφG x hx
  have hN₂ : tensorRoundL2 Y ≤ K*N₂ := by
    have he : (fun x : Amb n => -(-φ x)) = φ := funext fun x => neg_neg _
    simpa only [he] using tensorHeat_weighted_dual_to_mass hn hG hφ.neg hΛ hr ht h₂ hNeg
      (by simpa only [he] using hDualG)
  have hId : roundTensorPair n X Y = roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) G) := by
    change roundTensorPair n (exponentialTensor (fun x => -φ x) U) Y = _
    rw [roundTensorPair_exp_move,show exponentialTensor (fun x => -φ x) Y = V from exponentialTensor_cancel_neg φ V]
    have hSelf := roundTensorPair_heat_selfAdjoint_all hn (Real.toNNReal r) hF.continuous
      (tensorRotationHeat_continuous hn (Real.toNNReal r) hG.continuous)
    change _ = roundTensorPair n _ (tensorRotationHeat hn (Real.toNNReal l) _) 
    rw [← hSelf]
    have hSemi : tensorRotationHeat hn (Real.toNNReal r) V = tensorRotationHeat hn (Real.toNNReal l) G := by
      funext x
      have he := tensorRotationHeat_semigroup hn (Real.toNNReal r) (Real.toNNReal r) hG.continuous x
      rw [← Real.toNNReal_add hr.le hr.le,show r+r = l by unfold r; ring] at he
      exact he.symm
    rw [hSemi]
  have hK : 0 ≤ K := by unfold K; positivity
  rw [← hId]
  calc
    _ ≤ tensorRoundL2 X*tensorRoundL2 Y := roundTensorPair_abs_le X Y hSmoothX.continuous hSmoothY.continuous
    _ ≤ (K*N₁)*(K*N₂) := mul_le_mul hN₁ hN₂ (tensorRoundL2_nonneg Y) (mul_nonneg hK h₁)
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
