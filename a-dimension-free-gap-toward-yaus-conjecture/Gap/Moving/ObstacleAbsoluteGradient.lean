module

public import Gap.Moving.ObstacleMassBudget
public import Gap.Moving.TangentialHeatScore
public import Gap.Moving.WeakCutoffKilling

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace

namespace YauGap.Moving

open YauGap.Selection YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem admissible_norm_apply_le {x z : Amb n} {A₀ : End n} (hA : Admissible x A₀) :
    ‖A₀ z‖ ≤ ‖z‖ := by
  have h₁ := admissible_quadratic_contraction hA z
  have h₂ := real_inner_le_norm (A₀ z) z
  by_contra h
  have hlt := lt_of_not_ge h
  have hPos : 0 < ‖A₀ z‖ := (norm_nonneg z).trans_lt hlt
  exact (not_lt_of_ge (h₁.trans h₂)) (by
    rw [sq]
    exact mul_lt_mul_of_pos_left hlt hPos)

theorem obstacle_relativeEnergy_mul_weight (p : RoundDensityBounds ρ)
    (u : RoundDomain n) (b : ℝ) (x : Amb n) :
    obstacleWeight b (weightedH2Value p u) x*obstacleRelativeEnergy b p A u x =
      ⟪A x (obstacleWeightedGrad b p u x),obstacleWeightedGrad b p u x⟫_ℝ := by
  let W := obstacleWeight b (weightedH2Value p u)
  let D := obstacleWeightedGrad b p u
  change W x * (⟪A x (D x),D x⟫_ℝ / W x) = ⟪A x (D x),D x⟫_ℝ
  by_cases h : W x = 0
  · have hZ : max ((weightedH2Value p u) x-b) 0 = 0 := by
      have h' := h
      change (max ((weightedH2Value p u) x-b) 0)^4 = 0 at h'
      by_contra hne
      exact pow_ne_zero 4 hne h'
    have hD : D x = 0 := by
      unfold D obstacleWeightedGrad
      rw [hZ]
      simp
    simp only [h,zero_mul,hD,map_zero,inner_zero_right]
  · field_simp

/-- The absolute weighted derivative of the actual weak obstacle is
controlled by its mass and relative strain. -/

theorem obstacleAbsoluteGradient_integrable_budget (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (u : RoundDomain n) (b M : ℝ)
    (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value p u)
    let E := obstacleRelativeEnergy b p A u
    let D := obstacleWeightedGrad b p u
    Integrable (fun y => ‖A y (D y)‖) τ ∧
      (∫ y, ‖A y (D y)‖ ∂τ) ≤ ((∫ y, W y ∂τ)+(∫ y, E y ∂τ))/2 := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let E := obstacleRelativeEnergy b p A u
  let D := obstacleWeightedGrad b p u
  let F := fun y => (W y+E y)/2
  have hWi := obstacleWeight_integrable p pair u b M hu
  have hEi := obstacleRelativeEnergy_integrable p pair u b M hu
  have hDi := obstacleWeightedGrad_integrable p pair u (b := b) hu
  have hFi : Integrable F τ := (hWi.add hEi).div_const _
  have hE₀ := obstacleRelativeEnergy_nonneg p pair u b
  have hM : AEStronglyMeasurable (fun y => A y (D y)) τ :=
    (show Continuous (fun p : End n × Amb n => p.1 p.2) from continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (pair.2.1.continuous.aestronglyMeasurable.prodMk hDi.aestronglyMeasurable)
  have hB : ∀ᵐ y ∂τ, ‖A y (D y)‖ ≤ F y := by
    filter_upwards [pair.2.2.1.2.2.2.1,hE₀] with y hy he
    have h₀ := admissible_quadratic_contraction hy (D y)
    rw [← obstacle_relativeEnergy_mul_weight p u b y] at h₀
    change 0 ≤ E y at he
    change ‖A y (D y)‖^2 ≤ W y*E y at h₀
    have hW : 0 ≤ W y := obstacleWeight_nonneg _ _ _
    change ‖A y (D y)‖ ≤ (W y+E y)/2
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by nlinarith only [h₀,sq_nonneg (W y-E y)])
  have hI : Integrable (fun y => ‖A y (D y)‖) τ :=
    (hFi.mono' hM.norm (hB.mono fun y hy => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hy))
  refine ⟨hI,(integral_mono_ae hI hFi hB).trans_eq ?_⟩
  unfold F
  rw [integral_div,integral_add hWi hEi]

end YauGap.Moving
