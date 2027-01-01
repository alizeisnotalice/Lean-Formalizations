module

public import Gap.Selection.RotationTensorLocalizedHeat

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

theorem roundTensorPair_heat_time_continuous (hn : 0 < n)
    {F G : Amb n → End n} (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun r : ℝ => roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal r) G)) := by
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let T : ℝ → Amb n → ℝ := fun r x => ⟪J (F x),J (tensorRotationHeat hn (Real.toNNReal r) G x)⟫_ℝ
  have hc : Continuous (Function.uncurry T) :=
    (J.continuous.comp (hF.comp continuous_snd)).inner
      (J.continuous.comp (tensorRotationHeat_joint_continuous hn hG))
  exact (Smoothing.round_param n).continuous_integral hc

/-- The separated rank-two heat primitive and endpoint estimates. -/
theorem tensorPrimitive_localized_by_level {A : ℝ} (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, ∀ hn : 0 < n,
      ∀ (g : Amb n → ℝ), ContDiff ℝ ∞ g →
      ∀ L > 0, (∀ x, ‖x‖ = Real.sqrt n → ‖gradS g x‖ ≤ A/Real.sqrt L) →
      ∀ a d : ℝ, 1 ≤ d → ∀ (F G : Amb n → End n), ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      (∀ x, ‖x‖ = Real.sqrt n → g x < a+d → F x = 0) →
      (∀ x, ‖x‖ = Real.sqrt n → a < g x → G x = 0) →
      ∀ t > 0, ∀ N₁ ≥ (0:ℝ), ∀ N₂ ≥ (0:ℝ), TensorDualBound t F N₁ → TensorDualBound t G N₂ →
      let f l := roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) G)
      |∫ l in 0..L,f l| ≤ C*(1+L/t)*Real.exp (-c*d^2)*N₁*N₂ ∧
      L*|f L| ≤ C*(1+L/t)*Real.exp (-c*d^2)*N₁*N₂ := by
  obtain ⟨c,hc,h⟩ := tensorHeat_localized_by_level hA
  let C := max 6 (12/c)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C,c/2,hC,half_pos hc,?_⟩
  intro n hn g hg L hL hGrad a d hd F G hF hG hSF hSG t ht N₁ h₁ N₂ h₂ hD₁ hD₂
  let f r := roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal r) G)
  have hf : Continuous f := roundTensorPair_heat_time_continuous hn hF.continuous hG.continuous
  have hBound (l : ℝ) (hl : 0 < l) : |f l| ≤
      (6*N₁*N₂)*(1/t+1/l)*Real.exp (-c*d^2*(L/l)) := by
    refine (h n hn g hg L hL hGrad a d (zero_lt_one.trans_le hd) F G hF hG hSF hSG
      t ht N₁ h₁ N₂ h₂ hD₁ hD₂ l hl).trans_eq ?_
    ring
  have hMono : Real.exp (-c*d^2) ≤ Real.exp (-(c/2)*d^2) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hc.le (sq_nonneg d)])
  constructor
  · refine (gaussian_heat_integral_bound hc hd ht hL (by positivity : 0 ≤ 6*N₁*N₂)
      (hf.intervalIntegrable 0 L) (fun l hl => hBound l hl.1)).trans ?_
    calc
      _ = (12/c)*(1+L/t)*Real.exp (-(c/2)*d^2)*N₁*N₂ := by
        rw [show -(c*d^2/2) = -(c/2)*d^2 by ring]
        ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · apply (mul_le_mul_of_nonneg_left (hBound L hL) hL.le).trans
    rw [div_self hL.ne',mul_one]
    calc
      _ = 6*(1+L/t)*Real.exp (-c*d^2)*N₁*N₂ := by field_simp [hL.ne',ht.ne']; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

end YauGap.Selection
