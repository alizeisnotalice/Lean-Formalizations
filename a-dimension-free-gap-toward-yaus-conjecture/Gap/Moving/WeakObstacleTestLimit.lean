module

public import Gap.Moving.WeakObstacleFirstGreen

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- First-order weak Green testing by a uniform first-jet limit of
physical smooth functions. -/
theorem weak_obstacle_first_green_approx (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (u : RoundDomain n) (b M : ℝ)
    (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    {F : Amb n → ℝ} {G : Amb n → Amb n}
    (hApprox : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |F x-f x| ≤ δ ∧ ‖G x-gradS f x‖ ≤ δ) :
    (∫ y, ⟪obstacleWeightedGrad b p u y,A y (G y)⟫_ℝ ∂weighted ρ) =
      ∫ y, obstacleStressExpression b p pair u y*F y ∂weighted ρ := by
  let τ := weighted ρ
  let D := obstacleWeightedGrad b p u
  let L := obstacleStressExpression b p pair u
  let δ (j : ℕ) : ℝ := 1/(↑j+1)
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hδ₁ (j : ℕ) : δ j ≤ 1 := by
    unfold δ
    exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  have hδT : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hfA using fun j => hApprox (δ j) (hδ j)
  have hτ := pair.2.2.1.2.1
  have hDi := obstacleWeightedGrad_integrable p pair u (b := b) hu
  have hLi := obstacleStressExpression_integrable p pair u b M hu
  obtain ⟨B,hB⟩ := norm_ae_bounded_round hτ pair.2.1.continuous.continuousOn
  obtain ⟨B₀,hB₀⟩ := norm_ae_bounded_round hτ (hf 0).continuous.continuousOn
  obtain ⟨B₁,hB₁⟩ := norm_ae_bounded_round hτ (contDiff_gradS (hf 0)).continuous.continuousOn
  let R := max 0 B
  let C := max 0 (max B₀ B₁)+2
  have hR : 0 ≤ R := le_max_left _ _
  have hC : 0 ≤ C := by unfold C; positivity
  have hF : ∀ᵐ y ∂τ, ∀ j, ‖f j y‖ ≤ C ∧ ‖gradS (f j) y‖ ≤ C := by
    filter_upwards [hτ,hB₀,hB₁] with y hy h₀ h₁
    intro j
    have hx₀ : ‖f j y-F y‖ ≤ δ j := by rw [Real.norm_eq_abs,abs_sub_comm]; exact (hfA j y hy).1
    have hv₀ : ‖F y-f 0 y‖ ≤ δ 0 := by rw [Real.norm_eq_abs]; exact (hfA 0 y hy).1
    have hx₁ : ‖gradS (f j) y-G y‖ ≤ δ j := by rw [norm_sub_rev]; exact (hfA j y hy).2
    have hv₁ := (hfA 0 y hy).2
    have hAj := norm_le_norm_sub_add (f j y) (F y)
    have hA₀ := norm_le_norm_sub_add (F y) (f 0 y)
    have hBj := norm_le_norm_sub_add (gradS (f j) y) (G y)
    have hB₀ := norm_le_norm_sub_add (G y) (gradS (f 0) y)
    have hC₀ : B₀ ≤ max 0 (max B₀ B₁) := (le_max_left _ _).trans (le_max_right _ _)
    have hC₁ : B₁ ≤ max 0 (max B₀ B₁) := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨by unfold C; linarith only [hx₀,hv₀,hAj,hA₀,h₀,hC₀,hδ₁ j,hδ₁ 0],
      by unfold C; linarith only [hx₁,hv₁,hBj,hB₀,h₁,hC₁,hδ₁ j,hδ₁ 0]⟩
  have hLim (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      Tendsto (fun j => f j y) atTop (𝓝 (F y)) ∧
      Tendsto (fun j => gradS (f j) y) atTop (𝓝 (G y)) := by
    constructor <;> rw [tendsto_iff_dist_tendsto_zero]
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT
        (fun _ => dist_nonneg) (fun j => by rw [Real.dist_eq,abs_sub_comm]; exact (hfA j y hy).1)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT
        (fun _ => dist_nonneg) (fun j => by rw [dist_eq_norm,norm_sub_rev]; exact (hfA j y hy).2)
  have hLlim : Tendsto (fun j => ∫ y, L y*f j y ∂τ) atTop (𝓝 (∫ y, L y*F y ∂τ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => C*‖L y‖)
      (fun j => hLi.aestronglyMeasurable.mul (hf j).continuous.aestronglyMeasurable)
      (hLi.norm.const_mul C)
    · intro j
      filter_upwards [hF] with y hy
      change ‖L y*f j y‖ ≤ C*‖L y‖
      rw [mul_comm (L y) (f j y),norm_mul]
      exact mul_le_mul_of_nonneg_right (hy j).1 (norm_nonneg _)
    · filter_upwards [hτ] with y hy
      exact (hLim y hy).1.const_mul (L y)
  have hIlim : Tendsto (fun j => ∫ y, ⟪D y,A y (gradS (f j) y)⟫_ℝ ∂τ) atTop
      (𝓝 (∫ y, ⟪D y,A y (G y)⟫_ℝ ∂τ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => (R*C)*‖D y‖)
      (fun j => hDi.aestronglyMeasurable.inner (pair.2.1.continuous.clm_apply
        (contDiff_gradS (hf j)).continuous).aestronglyMeasurable)
      (hDi.norm.const_mul (R*C))
    · intro j
      filter_upwards [hF,hB] with y hy hb
      change ‖⟪D y,A y (gradS (f j) y)⟫_ℝ‖ ≤ (R*C)*‖D y‖
      have hA : ‖A y (gradS (f j) y)‖ ≤ R*C :=
        ((A y).le_opNorm _).trans (mul_le_mul (hb.trans (le_max_right _ _))
          (hy j).2 (norm_nonneg _) hR)
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans_eq (mul_comm _ _))
    · filter_upwards [hτ] with y hy
      exact tendsto_const_nhds.inner (((A y).continuous.continuousAt.tendsto).comp (hLim y hy).2)
  exact tendsto_nhds_unique hIlim (hLlim.congr fun j =>
    (weak_obstacle_first_green hn p pair u b M hu (hf j)).symm)

end YauGap.Moving
