module

public import Gap.Moving.WeakBivectorTransport

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem obstacleWeightedGrad_integrable (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (u : RoundDomain n) {b M : ℝ} (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M) :
    Integrable (obstacleWeightedGrad b p u) (weighted ρ) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let G := roundH2Gradient u
  let Gw := weightedH2Gradient p u
  let a := fun y => 4*(max (weightedH2Value p u y-b) 0)^3
  have ha : AEStronglyMeasurable a τ := by dsimp only [a]; fun_prop
  have haB : ∀ᵐ y ∂τ, ‖a y‖ ≤ 4*(max (M-b) 0)^3 := by
    filter_upwards [hu] with y hy
    have hnon : 0 ≤ a y := by dsimp only [a]; positivity
    rw [Real.norm_of_nonneg hnon]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub_right hy _) le_rfl) 3) (by norm_num)
  have hGw : Integrable Gw τ := (Lp.memLp Gw).integrable (by norm_num)
  apply (hGw.bdd_smul _ ha haB).congr
  filter_upwards [weightedH2Gradient_ae p u] with y hy
  change a y • Gw y = a y • G y
  rw [show Gw y = G y from hy]

/-- Weak Killing integration by parts after a smooth moving cutoff,
including the precise additional strain from the derivative of the cutoff. -/
theorem weak_Killing_IBP_cutoff_quartic (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (u : RoundDomain n) {b M : ℝ} (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    (a d : Amb n) {χ K : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hK : ContDiff ℝ ∞ K) :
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
  let B := fun y => χ y*W y*fderiv ℝ K y (Y y)
  let C := fun y => W y*(K y* fderiv ℝ χ y (Y y))
  let Q := fun y => K y*χ y*⟪D y,Y y⟫_ℝ
  let R := fun y => K y*⟪χ y • D y+W y • gradS χ y,Y y⟫_ℝ
  change (∫ y, B y ∂τ) = -(∫ y, R y ∂τ)
  have hWi := obstacleWeight_integrable p pair u b M hu
  have hDi := obstacleWeightedGrad_integrable p pair u (b := b) hu
  have hY : Continuous Y := pair.2.1.continuous.clm_apply (planeKilling a d).continuous
  have hC : Continuous (fun y => K y*fderiv ℝ χ y (Y y)) :=
    hK.continuous.mul ((hχ.continuous_fderiv (by simp)).clm_apply hY)
  obtain ⟨M₀,hM₀⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hC.continuousOn
  have hCi : Integrable C τ := hWi.mul_bdd hC.aestronglyMeasurable hM₀
  have hB : Continuous (fun y => χ y*fderiv ℝ K y (Y y)) :=
    hχ.continuous.mul ((hK.continuous_fderiv (by simp)).clm_apply hY)
  obtain ⟨M₁,hM₁⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hB.continuousOn
  have hBi : Integrable B τ := (hWi.mul_bdd hB.aestronglyMeasurable hM₁).congr
    (ae_of_all _ fun y => by dsimp only [B]; ring)
  have hQC : Continuous (fun y => (K y*χ y) • Y y) := (hK.continuous.mul hχ.continuous).smul hY
  obtain ⟨M₂,hM₂⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hQC.continuousOn
  have hQi : Integrable Q τ := by
    let J := fun y => (K y*χ y) • Y y
    have hM₂' : ∀ᵐ y ∂τ, ‖J y‖ ≤ M₂ := hM₂
    refine ((hDi.norm.const_mul M₂).mono'
      (hDi.aestronglyMeasurable.inner hQC.aestronglyMeasurable) ?_).congr
      (ae_of_all _ fun y => by
        change ⟪D y,J y⟫_ℝ = Q y
        rw [real_inner_smul_right])
    filter_upwards [hM₂'] with y hy
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hRaw := weak_Killing_IBP_quartic p pair u b M hu a d (hK.mul hχ)
  change (∫ y, W y*fderiv ℝ (K*χ) y (Y y) ∂τ) =
    -(∫ y, (K y*χ y)*⟪D y,Y y⟫_ℝ ∂τ) at hRaw
  have hL : (∫ y, W y*fderiv ℝ (K*χ) y (Y y) ∂τ) = (∫ y, B y ∂τ)+(∫ y, C y ∂τ) := by
    rw [← integral_add hBi hCi]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change W y*(fderiv ℝ (K*χ) y) (Y y) = B y+C y
    rw [fderiv_mul (hK.differentiable (by simp) y) (hχ.differentiable (by simp) y)]
    change W y*(K y*(fderiv ℝ χ y) (Y y)+χ y*(fderiv ℝ K y) (Y y)) = B y+C y
    dsimp only [B,C]
    ring
  have hR : (∫ y, R y ∂τ) = (∫ y, Q y ∂τ)+(∫ y, C y ∂τ) := by
    rw [← integral_add hQi hCi]
    apply integral_congr_ae
    filter_upwards [pair.2.2.1.2.2.2.1] with y hy
    have hTan : ⟪y,Y y⟫_ℝ = 0 := by
      change ⟪y,A y (planeKilling a d y)⟫_ℝ = 0
      rw [← hy.2.1,hy.1,inner_zero_left]
    have hGrad : ⟪gradS χ y,Y y⟫_ℝ = fderiv ℝ χ y (Y y) :=
      (real_inner_comm _ _).trans (inner_gradS_tangent hTan)
    dsimp only [R,Q,C]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hGrad]
    ring
  rw [hL] at hRaw
  rw [hR]
  change (∫ y, B y ∂τ)+(∫ y, C y ∂τ) = -(∫ y, Q y ∂τ) at hRaw
  linarith only [hRaw]

end YauGap.Moving
