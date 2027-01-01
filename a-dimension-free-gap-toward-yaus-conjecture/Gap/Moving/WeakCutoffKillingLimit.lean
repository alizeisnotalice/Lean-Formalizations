module

public import Gap.Moving.WeakCutoffKilling
public import Gap.Moving.SharpHighCutoffApprox

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Killing integration by parts for a cutoff with uniform smooth first-jet
approximants. The spherical stress tests, the weak obstacle and its
derivative are the actual ones. -/
theorem weak_Killing_IBP_approx_cutoff_quartic (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (u : RoundDomain n) {b M : ℝ} (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    (a d : Amb n) {χ K : Amb n → ℝ} (hK : ContDiff ℝ ∞ K)
    (hχ : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |χ x-f x| ≤ δ ∧ ‖gradS χ x-gradS f x‖ ≤ δ) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value p u)
    let D := obstacleWeightedGrad b p u
    let Y := fun y => A y (planeKilling a d y)
    (∫ y, (χ y*W y)*fderiv ℝ K y (Y y) ∂τ) =
      -(∫ y, K y*⟪χ y • D y+W y • gradS χ y,Y y⟫_ℝ ∂τ) := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let D := obstacleWeightedGrad b p u
  let Y := fun y => A y (planeKilling a d y)
  let T := fun y => K y • Y y
  let k := fun y => W y*fderiv ℝ K y (Y y)
  let L (f : Amb n → ℝ) := fun y => f y*k y
  let R (f : Amb n → ℝ) := fun y => ⟪f y • D y+W y • gradS f y,T y⟫_ℝ
  let δ (j : ℕ) : ℝ := 1/(↑j+1)
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hδ₁ (j : ℕ) : δ j ≤ 1 := by
    unfold δ
    exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  have hδT : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hA using fun j => hχ (δ j) (hδ j)
  have hτ := pair.2.2.1.2.1
  have hWi := obstacleWeight_integrable p pair u b M hu
  have hDi := obstacleWeightedGrad_integrable p pair u (b := b) hu
  have hY : Continuous Y := pair.2.1.continuous.clm_apply (planeKilling a d).continuous
  have hT : Continuous T := hK.continuous.smul hY
  have hkC : Continuous (fun y => fderiv ℝ K y (Y y)) :=
    (hK.continuous_fderiv (by simp)).clm_apply hY
  obtain ⟨B₀,hB₀⟩ := norm_ae_bounded_round hτ hkC.continuousOn
  have hki : Integrable k τ := hWi.mul_bdd hkC.aestronglyMeasurable hB₀
  obtain ⟨B,hB⟩ := norm_ae_bounded_round hτ hT.continuousOn
  obtain ⟨D₀,hD₀⟩ := norm_ae_bounded_round hτ (hf 0).continuous.continuousOn
  obtain ⟨D₁,hD₁⟩ := norm_ae_bounded_round hτ (contDiff_gradS (hf 0)).continuous.continuousOn
  let C := max 0 (max D₀ D₁)+2
  let H := max 0 B
  have hH : 0 ≤ H := le_max_left _ _
  have hC : 0 ≤ C := by unfold C; positivity
  have hX : ∀ᵐ y ∂τ, ∀ j, ‖f j y‖ ≤ C ∧ ‖gradS (f j) y‖ ≤ C := by
    filter_upwards [hτ,hD₀,hD₁] with y hy h₀ h₁
    intro j
    have hx₀ : ‖f j y-χ y‖ ≤ δ j := by
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact (hA j y hy).1
    have hv₀ : ‖χ y-f 0 y‖ ≤ δ 0 := by rw [Real.norm_eq_abs]; exact (hA 0 y hy).1
    have hx₁ : ‖gradS (f j) y-gradS χ y‖ ≤ δ j := by
      rw [norm_sub_rev]
      exact (hA j y hy).2
    have hv₁ := (hA 0 y hy).2
    have hAj := norm_le_norm_sub_add (f j y) (χ y)
    have hA₀ := norm_le_norm_sub_add (χ y) (f 0 y)
    have hBj := norm_le_norm_sub_add (gradS (f j) y) (gradS χ y)
    have hB₀ := norm_le_norm_sub_add (gradS χ y) (gradS (f 0) y)
    have hC₀ : D₀ ≤ max 0 (max D₀ D₁) := (le_max_left _ _).trans (le_max_right _ _)
    have hC₁ : D₁ ≤ max 0 (max D₀ D₁) := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨by unfold C; linarith only [hx₀,hv₀,hAj,hA₀,h₀,hC₀,hδ₁ j,hδ₁ 0],
      by unfold C; linarith only [hx₁,hv₁,hBj,hB₀,h₁,hC₁,hδ₁ j,hδ₁ 0]⟩
  have hLim (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      Tendsto (fun j => f j y) atTop (𝓝 (χ y)) ∧
      Tendsto (fun j => gradS (f j) y) atTop (𝓝 (gradS χ y)) := by
    constructor <;> rw [tendsto_iff_dist_tendsto_zero]
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT
        (fun _ => dist_nonneg) (fun j => by rw [Real.dist_eq,abs_sub_comm]; exact (hA j y hy).1)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT
        (fun _ => dist_nonneg) (fun j => by rw [dist_eq_norm,norm_sub_rev]; exact (hA j y hy).2)
  have hLlim : Tendsto (fun j => ∫ y, L (f j) y ∂τ) atTop (𝓝 (∫ y, L χ y ∂τ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => C*‖k y‖)
      (fun j => (hf j).continuous.aestronglyMeasurable.mul hki.aestronglyMeasurable)
      (hki.norm.const_mul C)
    · intro j
      filter_upwards [hX] with y hy
      change ‖f j y*k y‖ ≤ C*‖k y‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hy j).1 (norm_nonneg _)
    · filter_upwards [hτ] with y hy
      exact (hLim y hy).1.mul_const (k y)
  have hRlim : Tendsto (fun j => ∫ y, R (f j) y ∂τ) atTop (𝓝 (∫ y, R χ y ∂τ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun y => (C*H)*‖D y‖+(C*H)*‖W y‖)
      (fun j => (((hf j).continuous.aestronglyMeasurable.smul hDi.aestronglyMeasurable).add
        (hWi.aestronglyMeasurable.smul (contDiff_gradS (hf j)).continuous.aestronglyMeasurable)).inner
          hT.aestronglyMeasurable)
      ((hDi.norm.const_mul (C*H)).add (hWi.norm.const_mul (C*H)))
    · intro j
      filter_upwards [hX,hB] with y hy hb'
      change ‖⟪f j y • D y+W y • gradS (f j) y,T y⟫_ℝ‖ ≤ _
      have hNorm : ‖f j y • D y+W y • gradS (f j) y‖ ≤ C*‖D y‖+‖W y‖*C := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hy j).1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hy j).2 (norm_nonneg _))
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul hNorm (hb'.trans (le_max_right _ _))
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    · filter_upwards [hτ] with y hy
      exact (((hLim y hy).1.smul_const (D y)).add
        (tendsto_const_nhds.smul (hLim y hy).2)).inner tendsto_const_nhds
  have hEq (j : ℕ) : (∫ y, L (f j) y ∂τ) = -(∫ y, R (f j) y ∂τ) := by
    have h := weak_Killing_IBP_cutoff_quartic p pair u (b := b) hu a d (hf j) hK
    change (∫ y, (f j y*W y)*fderiv ℝ K y (Y y) ∂τ) =
      -(∫ y, K y*⟪f j y • D y+W y • gradS (f j) y,Y y⟫_ℝ ∂τ) at h
    simpa only [L,R,T,k,mul_assoc,real_inner_smul_right] using h
  have he := tendsto_nhds_unique hLlim (hRlim.neg.congr (fun j => (hEq j).symm))
  simpa only [L,R,T,k,mul_assoc,real_inner_smul_right] using he

end YauGap.Moving
