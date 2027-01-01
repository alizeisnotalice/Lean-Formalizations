module

public import Gap.Moving.SharpOmittedSource

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The cut-off derivative strain is integrable against the actual
stress, and its relative-energy denominator retains the original W. -/
theorem sharp_omitted_strain_integrable (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (u : RoundDomain n) {s t b M J : ℝ} {v : Amb n → ℝ}
    (huM : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    (hGi : Integrable (sharpHighObstacleGradient s t b p u v) (weighted ρ))
    (hg : ∀ᵐ y ∂weighted ρ, ‖gradS (sharpHighMovingCutoff s t v) y‖ ≤ J) :
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value p u)
    let G := sharpHighObstacleGradient s t b p u v
    let S := sharpHighObstacleStrain s t b p A u v
    Integrable S τ ∧ 0 ≤ᵐ[τ] S ∧ (∀ y, W y*S y = ⟪A y (G y),G y⟫_ℝ) := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let G := sharpHighObstacleGradient s t b p u v
  let S := sharpHighObstacleStrain s t b p A u v
  let E := obstacleRelativeEnergy b p A u
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hEi := obstacleRelativeEnergy_integrable p pair u b M huM
  have hTest : ∀ᵐ y ∂τ, 0 ≤ S y ∧ S y ≤ 2*E y+2*W y*J^2 := by
    filter_upwards [pair.2.2.1.2.2.2.1,hg] with y hA hy
    exact sharpHighObstacleStrain_le p u hA hy
  have hSm : AEStronglyMeasurable S τ := by
    have hA : Continuous (fun p : End n × Amb n => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    have hAG := hA.comp_aestronglyMeasurable (pair.2.1.continuous.aestronglyMeasurable.prodMk hGi.aestronglyMeasurable)
    have hQ : AEMeasurable (fun y => ⟪A y (G y),G y⟫_ℝ) τ := (hAG.inner hGi.aestronglyMeasurable).aemeasurable
    exact (hQ.div hWi.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  constructor
  · refine ((hEi.const_mul 2).add (hWi.const_mul (2*J^2))).mono' hSm ?_
    filter_upwards [hTest] with y hy
    rw [Real.norm_of_nonneg hy.1]
    exact hy.2.trans_eq (by dsimp only [Pi.add_apply]; ring)
  · refine ⟨hTest.mono fun _ h => h.1,?_⟩
    intro y
    let z := max (weightedH2Value p u y-b) 0
    change W y*(⟪A y (G y),G y⟫_ℝ / W y) = ⟪A y (G y),G y⟫_ℝ
    by_cases hz : z = 0
    · have hW : W y = z^4 := rfl
      have hD : obstacleWeightedGrad b p u y = (4*z^3) • Selection.roundH2Gradient u y := rfl
      have hG : G y = 0 := by
        change sharpHighMovingCutoff s t v y • obstacleWeightedGrad b p u y +
          W y • gradS (sharpHighMovingCutoff s t v) y = 0
        rw [hW,hD,hz]
        simp
      rw [hG,map_zero,inner_zero_right,zero_div,mul_zero]
    · have hW : W y ≠ 0 := pow_ne_zero _ hz
      field_simp [hW]

end YauGap.Moving
