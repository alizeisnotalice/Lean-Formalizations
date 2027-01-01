module

public import Gap.Selection.RotationTensorDaviesNorm
public import Gap.Selection.RotationTensorPairAdjoint

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

/-- A bound for the genuine volume dual norm on smooth tensor tests. -/
def TensorDualBound (t : ℝ) (F : Amb n → End n) (N : ℝ) : Prop :=
  ∀ V : Amb n → End n, ContDiff ℝ ∞ V →
    |roundTensorPair n F V| ≤ N*tensorRoundH1 t V

theorem exponentialTensor_neg_cancel (φ : Amb n → ℝ) (F : Amb n → End n) :
    exponentialTensor φ (exponentialTensor (fun x => -φ x) F) = F := by
  funext x
  change Real.exp (φ x) • (Real.exp (-φ x) • F x) = _
  rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem exponentialTensor_cancel_neg (φ : Amb n → ℝ) (F : Amb n → End n) :
    exponentialTensor (fun x => -φ x) (exponentialTensor φ F) = F := by
  funext x
  change Real.exp (-φ x) • (Real.exp (φ x) • F x) = _
  rw [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

theorem roundTensorPair_exp_move (φ : Amb n → ℝ) (F V : Amb n → End n) :
    roundTensorPair n (exponentialTensor φ F) V =
      roundTensorPair n F (exponentialTensor φ V) := by
  unfold roundTensorPair
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪Geometry.tensorCoordinates (exponentialTensor φ F x),Geometry.tensorCoordinates (V x)⟫_ℝ =
      ⟪Geometry.tensorCoordinates (F x),Geometry.tensorCoordinates (exponentialTensor φ V x)⟫_ℝ
    rw [exponentialTensor_value,exponentialTensor_value,real_inner_smul_left,real_inner_smul_right]

theorem tensorRoundL2_sq (F : Amb n → End n) :
    (tensorRoundL2 F)^2 = roundTensorPair n F F := by
  unfold tensorRoundL2 roundTensorPair
  have h : 0 ≤ ∫ x,hsSq (F x) ∂round n := integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.sq_sqrt h]
  simp only [real_inner_self_eq_norm_sq,hsSq]

theorem roundTensorPair_abs_le (F G : Amb n → End n) (hF : Continuous F) (hG : Continuous G) :
    |roundTensorPair n F G| ≤ tensorRoundL2 F*tensorRoundL2 G := by
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  exact integral_inner_abs_le_norm_factors
    ((Smoothing.round_param n).integrable ((J.continuous.comp hF).norm.pow 2))
    ((Smoothing.round_param n).integrable ((J.continuous.comp hG).norm.pow 2))

theorem tensorHeat_weighted_dual_to_mass (hn : 0 < n)
    {F : Amb n → End n} (hF : ContDiff ℝ ∞ F)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Λ l t N : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 < l) (ht : 0 < t) (hN : 0 ≤ N)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ)
    (hDual : TensorDualBound t (exponentialTensor (fun x => -φ x) F) N) :
    tensorRoundL2 (exponentialTensor (fun x => -φ x) (tensorRotationHeat hn (Real.toNNReal l) F)) ≤
      Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)*N := by
  let Y := exponentialTensor (fun x => -φ x) (tensorRotationHeat hn (Real.toNNReal l) F)
  let X := exponentialTensor (fun x => -φ x) Y
  let W := exponentialTensor φ (tensorRotationHeat hn (Real.toNNReal l) X)
  let K := Real.sqrt (t⁻¹+2/l+2*Λ^2)*Real.exp (2*Λ^2*l)
  have hK : 0 ≤ K := by unfold K; positivity
  have hY : ContDiff ℝ ∞ Y := exponentialTensor_smooth hφ.neg (tensorRotationHeat_contDiff hn _ hF)
  have hX : ContDiff ℝ ∞ X := exponentialTensor_smooth hφ.neg hY
  have hW : ContDiff ℝ ∞ W := exponentialTensor_smooth hφ (tensorRotationHeat_contDiff hn _ hX)
  have hBound := tensorRoundH1_weighted_heat hn hX hφ hΛ hl ht hφG
  change tensorRoundH1 t W ≤ K * tensorRoundL2 (exponentialTensor φ X) at hBound
  rw [show exponentialTensor φ X = Y from exponentialTensor_neg_cancel φ Y] at hBound
  have hp : (tensorRoundL2 Y)^2 = roundTensorPair n (exponentialTensor (fun x => -φ x) F) W := by
    rw [tensorRoundL2_sq]
    calc
      roundTensorPair n Y Y =
          roundTensorPair n (tensorRotationHeat hn (Real.toNNReal l) F) X := roundTensorPair_exp_move _ _ _
      _ = roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) X) := by
        exact (roundTensorPair_heat_selfAdjoint_all hn _ hF.continuous hX.continuous).symm
      _ = _ := by
        rw [roundTensorPair_exp_move,show exponentialTensor (fun x => -φ x) W =
          tensorRotationHeat hn (Real.toNNReal l) X from exponentialTensor_cancel_neg φ _]
  have h := (le_abs_self (roundTensorPair n (exponentialTensor (fun x => -φ x) F) W)).trans
    ((hDual W hW).trans (mul_le_mul_of_nonneg_left hBound hN))
  rw [← hp] at h
  change tensorRoundL2 Y ≤ K*N
  by_cases hY₀ : tensorRoundL2 Y = 0
  · rw [hY₀]
    exact mul_nonneg hK hN
  have hPos := lt_of_le_of_ne (tensorRoundL2_nonneg Y) (Ne.symm hY₀)
  apply le_of_mul_le_mul_right _ hPos
  calc
    _ = (tensorRoundL2 Y)^2 := (pow_two _).symm
    _ ≤ N*(K*tensorRoundL2 Y) := h
    _ = _ := by ring

end YauGap.Selection
