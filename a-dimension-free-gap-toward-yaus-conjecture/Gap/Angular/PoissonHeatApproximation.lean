module

public import Gap.Angular.SymmetricStepLimit
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory NormedSpace Filter
open scoped Topology NNReal

@[expose] public section

namespace YauGap

variable {Γ ι E : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  [MeasurableSingletonClass Γ] [Monoid Γ] [MeasurableMul₂ Γ] [Fintype ι] [Nonempty ι]
  [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- Positive probability approximation with jump clock of rate
`t * number_of_planes / (n * h²)`. -/
noncomputable def poissonRotationApprox (step : ι → ℝ → Γ) (n t h : ℝ) : ProbabilityMeasure Γ :=
  ⟨compoundPoissonRotation (symmetricAtomicStep step h)
      (Real.toNNReal (t * ((Fintype.card ι : ℝ) / (n*h^2)))), inferInstance⟩

/-- Every finite tensor moment of the rotation approximation converges to
the exponential of its sum-of-squares generator. -/
theorem poissonRotationApprox_moment_tendsto
    (step : ι → ℝ → Γ) (m : Γ →* E) (hm : Continuous m) (D : ι → E)
    {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (hD : ∀ i s, m (step i s) = exp (s • D i)) :
    Tendsto (fun h : ℝ ↦ ∫ g, m g ∂(poissonRotationApprox step n t h : Measure Γ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (exp (t • ((1/(2*n)) • ∑ i, (D i)^2)))) := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  have he (h : ℝ) :
      (∫ g, m g ∂(poissonRotationApprox step n t h : Measure Γ)) =
        exp (t • (((Fintype.card ι : ℝ) / (n*h^2)) • ((∫ g, m g ∂symmetricAtomicStep step h)-1))) := by
    unfold poissonRotationApprox
    rw [ProbabilityMeasure.coe_mk, integral_compoundPoissonRotation_representation m hm,
      Real.coe_toNNReal _ (by positivity), smul_smul]
  simp_rw [he]
  exact (exp_continuous.tendsto _).comp
    ((symmetricAtomicStep_generator_limit step m hm D hn hD).const_smul t)

end YauGap
