module

public import Gap.Angular.RotationHeat

open MeasureTheory Filter NormedSpace
open scoped Topology Matrix.Norms.L2Operator MeasureTheory

@[expose] public section

namespace YauGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Γ" => unitary (H →L[ℝ] H)

/-- The small-angle compound Poisson approximation converges as a probability,
by compactness and uniqueness from all matrix moments. -/
theorem poissonRotationApprox_tendsto_rotationHeatProbability
    (b : OrthonormalBasis ι ℝ H) {n : ℝ} (hn : 0 < n) (t : NNReal) :
    Tendsto (poissonRotationApprox (fun p : ι × ι ↦ coordinateRotation (b p.1) (b p.2)) n t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (rotationHeatProbability b n hn t)) := by
  let step : ι × ι → ℝ → Γ := fun p ↦ coordinateRotation (b p.1) (b p.2)
  let ν (h : ℝ) : ProbabilityMeasure Γ := poissonRotationApprox step n t h
  change Tendsto ν _ _
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hμ
  apply ProbabilityMeasure.toMeasure_injective
  apply rotation_probability_eq_of_moments b
  intro k
  let F (ρ : ProbabilityMeasure Γ) := ∫ g, rotationMomentRepresentation b k g ∂(ρ : Measure Γ)
  have hF : Continuous F := ProbabilityMeasure.continuous_integral_of_compactSpace
    (⟨_, continuous_rotationMomentRepresentation b k⟩ : C(Γ, Matrix (Fin k → ι) (Fin k → ι) ℝ))
  have hT : Tendsto (F ∘ ν) (𝓝[≠] (0 : ℝ))
      (𝓝 (F (rotationHeatProbability b n hn t))) := by
    rw [show F (rotationHeatProbability b n hn t) =
        exp ((t : ℝ) • representedRotationGenerator b n k) from
      rotationHeatProbability_moment b hn t k]
    exact poissonRotationApprox_moment_tendsto step (rotationMomentRepresentation b k)
      (continuous_rotationMomentRepresentation b k)
      (fun p ↦ coordinateMomentGenerator b k (b p.1) (b p.2)) hn (by positivity)
      (fun p s ↦ coordinateRotation_moment_exp b k (b p.1) (b p.2) s)
  rw [MapClusterPt, ClusterPt] at hμ
  have h₁ := hF.continuousAt (x := μ) |>.tendsto.mono_left
    (inf_le_left (b := Filter.map ν (𝓝[≠] (0 : ℝ))))
  have h₂ : Tendsto F (𝓝 μ ⊓ Filter.map ν (𝓝[≠] (0 : ℝ)))
      (𝓝 (F (rotationHeatProbability b n hn t))) := by
    apply Tendsto.mono_left _ inf_le_right
    simpa only [Tendsto, Filter.map_map] using hT
  exact tendsto_nhds_unique h₁ h₂

end YauGap
