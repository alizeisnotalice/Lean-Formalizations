module

public import Gap.Paper.FixedRankWeightedPair
public import Gap.Selection.LocalizedHeatPlateau
public import Gap.Selection.LocalizedHeatOptimize

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankDualBound_congr_ae {t N : ℝ} {F G : Amb n → FixedRank n rank}
    (h : F =ᵐ[round n] G) (hF : FixedRankDualBound t F N) : FixedRankDualBound t G N := by
  intro V hV
  have hEq : roundFixedRankPair n F V = roundFixedRankPair n G V := by
    apply integral_congr_ae
    exact h.mono fun x hx => congrArg (fun Z => ⟪Z,V x⟫_ℝ) hx
  rw [← hEq]
  exact hF V hV

theorem fixedRankDualBound_const_smul {t N : ℝ} {F : Amb n → FixedRank n rank}
    (hF : FixedRankDualBound t F N) (b : ℝ) :
    FixedRankDualBound t (fun x => b • F x) (|b| * N) := by
  intro V hV
  have hEq : roundFixedRankPair n (fun x => b • F x) V = b*roundFixedRankPair n F V := by
    unfold roundFixedRankPair
    simp only [real_inner_smul_left,integral_const_mul]
  rw [hEq,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hF V hV) (abs_nonneg _)

/-- Localized real rotation heat for smooth rank-three sources separated
by a smooth level certificate. The constants depend only on the spatial
Lipschitz budget of that certificate. -/
theorem fixedRankHeat_localized_by_level {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ hn : 0 < n,
      ∀ (g : Amb n → ℝ), ContDiff ℝ ∞ g →
      ∀ L > 0, (∀ x, ‖x‖ = Real.sqrt n → ‖gradS g x‖ ≤ A/Real.sqrt L) →
      ∀ a d : ℝ, 0 < d → ∀ (F G : Amb n → FixedRank n rank), ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      (∀ x, ‖x‖ = Real.sqrt n → g x < a+d → F x = 0) →
      (∀ x, ‖x‖ = Real.sqrt n → a < g x → G x = 0) →
      ∀ t > 0, ∀ N₁ ≥ (0:ℝ), ∀ N₂ ≥ (0:ℝ), FixedRankDualBound t F N₁ → FixedRankDualBound t G N₂ →
      ∀ l > 0, |roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G)| ≤
        6*(1/t+1/l)*Real.exp (-c*d^2*(L/l))*N₁*N₂ := by
  obtain ⟨B,hB,hB'⟩ := smoothTransition_derivative_bound
  let C := B*A
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le hB) hA
  refine ⟨1/(16*C^2),by positivity,?_⟩
  intro n hn g hg L hL hGrad a d hd F G hF hG hSF hSG t ht N₁ h₁ N₂ h₂ hD₁ hD₂ l hl
  let α := d*L/(4*C^2*l)
  let Λ := α*C/Real.sqrt L
  let φ := heatPlateau α a d ∘ g
  have hα : 0 ≤ α := by unfold α; positivity
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  have hφ : ContDiff ℝ ∞ φ := (heatPlateau_smooth α a d).comp hg
  have hφG (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖gradS φ x‖ ≤ Λ := by
    have h := heatPlateau_gradient_bound (a := a) hg hB' (zero_le_one.trans hB) hα hd (hGrad x hx)
    exact h.trans_eq (by unfold Λ C; ring)
  have he₁ : (fun x => Real.exp (-α*d) • F x) =ᵐ[round n] exponentialFixedRank (fun x => -φ x) F := by
    filter_upwards [round_support n] with x hx
    by_cases h : g x < a+d
    · simp only [exponentialFixedRank,hSF x hx h]
      simp
    · have hs : φ x = α*d := heatPlateau_const hd (le_of_not_gt h)
      rw [exponentialFixedRank,hs,neg_mul]
  have he₂ : G =ᵐ[round n] exponentialFixedRank φ G := by
    filter_upwards [round_support n] with x hx
    by_cases h : a < g x
    · simp only [exponentialFixedRank,hSG x hx h]
      simp
    · have hs : φ x = 0 := heatPlateau_zero hd (le_of_not_gt h)
      rw [exponentialFixedRank,hs,Real.exp_zero,one_smul]
  have hDualF := fixedRankDualBound_congr_ae he₁ (fixedRankDualBound_const_smul hD₁ (Real.exp (-α*d)))
  rw [abs_of_nonneg (Real.exp_nonneg _)] at hDualF
  have hDualG := fixedRankDualBound_congr_ae he₂ hD₂
  have h := fixedRankHeat_weighted_dual_pair hn hF hG hφ hΛ hl ht
    (mul_nonneg (Real.exp_nonneg _) h₁) h₂ hφG hDualF hDualG
  refine h.trans ?_
  rw [← mul_assoc ((t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (davies_choose_exponent hC hd hL hl ht) h₁) h₂

end YauGap.Selection
