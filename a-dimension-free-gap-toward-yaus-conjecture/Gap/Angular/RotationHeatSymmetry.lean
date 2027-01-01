module

public import Gap.Angular.RotationHeatWeakLimit
public import Mathlib.Topology.Algebra.Star.Unitary

open MeasureTheory Filter
open scoped Topology MeasureTheory ENNReal

@[expose] public section

namespace YauGap

section CompoundPoisson

variable {G I : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
  [Group G] [MeasurableMul₂ G] [MeasurableInv G] [Fintype I] [Nonempty I]

private theorem map_inv_mconv (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    (μ ∗ₘ ν).map Inv.inv = (ν.map Inv.inv) ∗ₘ (μ.map Inv.inv) := by
  unfold Measure.mconv
  rw [Measure.map_map measurable_inv measurable_mul, Measure.map_prod_map _ _ measurable_inv measurable_inv,
    Measure.map_map measurable_mul (measurable_inv.prodMap measurable_inv)]
  have h : (Inv.inv ∘ fun p : G × G ↦ p.1*p.2) =
      ((fun p : G × G ↦ p.1*p.2) ∘ Prod.map Inv.inv Inv.inv) ∘ Prod.swap := by
    funext p
    simp [mul_inv_rev]
  rw [h, ← Measure.map_map (measurable_mul.comp (measurable_inv.prodMap measurable_inv)) measurable_swap,
    Measure.prod_swap]

private theorem mconv_measureConvPower_comm (μ : Measure G) [IsProbabilityMeasure μ] (k : ℕ) :
    μ ∗ₘ measureConvPower μ k = measureConvPower μ k ∗ₘ μ := by
  induction k with
  | zero => rw [measureConvPower, Measure.mconv_dirac_one, Measure.dirac_one_mconv]
  | succ k hk => rw [measureConvPower, ← Measure.mconv_assoc, hk]

private theorem measureConvPower_map_inv (μ : Measure G) [IsProbabilityMeasure μ]
    (hμ : μ.map Inv.inv = μ) (k : ℕ) : (measureConvPower μ k).map Inv.inv = measureConvPower μ k := by
  induction k with
  | zero => rw [measureConvPower, Measure.map_dirac' measurable_inv, inv_one]
  | succ k hk =>
      rw [measureConvPower, map_inv_mconv, hk, hμ, mconv_measureConvPower_comm]

private theorem compoundPoissonRotation_map_inv (μ : Measure G) [IsProbabilityMeasure μ]
    (hμ : μ.map Inv.inv = μ) (s : NNReal) : (compoundPoissonRotation μ s).map Inv.inv =
      compoundPoissonRotation μ s := by
  unfold compoundPoissonRotation
  rw [Measure.map_sum measurable_inv.aemeasurable]
  congr 1
  funext k
  rw [Measure.map_smul _ measurable_inv.aemeasurable, measureConvPower_map_inv μ hμ]

private theorem finiteAtomicLaw_map_inv (step : I → G) :
    (finiteAtomicLaw step).map Inv.inv = finiteAtomicLaw (Inv.inv ∘ step) := by
  unfold finiteAtomicLaw
  rw [Measure.map_smul _ measurable_inv.aemeasurable]
  simp_rw [← Measure.mapₗ_apply_of_measurable measurable_inv, map_sum,
    Measure.mapₗ_apply_of_measurable measurable_inv, Measure.map_dirac' measurable_inv,
    Function.comp_apply]

theorem symmetricAtomicStep_map_inv (step : I → ℝ → G)
    (hstep : ∀ i s, (step i s)⁻¹ = step i (-s)) (s : ℝ) :
    (symmetricAtomicStep step s).map Inv.inv = symmetricAtomicStep step s := by
  unfold symmetricAtomicStep
  rw [Measure.map_add _ _ measurable_inv, Measure.map_smul _ measurable_inv.aemeasurable,
    Measure.map_smul _ measurable_inv.aemeasurable, finiteAtomicLaw_map_inv, finiteAtomicLaw_map_inv]
  simp only [Function.comp_def, hstep, neg_neg, add_comm]

end CompoundPoisson

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The genuine compact rotational heat law is invariant under inversion. -/
theorem rotationHeatProbability_map_inv (b : OrthonormalBasis ι ℝ H) {n : ℝ}
    (hn : 0 < n) (t : NNReal) :
    (rotationHeatProbability b n hn t : Measure (unitary (H →L[ℝ] H))).map Inv.inv =
      rotationHeatProbability b n hn t := by
  let G := unitary (H →L[ℝ] H)
  let step : ι × ι → ℝ → G := fun p ↦ coordinateRotation (b p.1) (b p.2)
  let ν (h : ℝ) := poissonRotationApprox step n t h
  let μ := rotationHeatProbability b n hn t
  have hν : Tendsto ν (𝓝[≠] (0 : ℝ)) (𝓝 μ) :=
    poissonRotationApprox_tendsto_rotationHeatProbability b hn t
  have hνinv (h : ℝ) : ProbabilityMeasure.map (ν h) Inv.inv = ν h := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((compoundPoissonRotation (symmetricAtomicStep step h) _).map Inv.inv) = _
    apply compoundPoissonRotation_map_inv
    apply symmetricAtomicStep_map_inv
    intro p s
    exact (coordinateRotation_neg _ _ _).symm
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ hν
    (continuous_inv : Continuous (Inv.inv : G → G))
  simp_rw [hνinv] at hmap
  exact congrArg (fun ρ : ProbabilityMeasure G ↦ (ρ : Measure G)) (tendsto_nhds_unique hmap hν)

end YauGap
