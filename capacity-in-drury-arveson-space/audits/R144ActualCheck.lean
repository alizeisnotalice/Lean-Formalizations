module

public import R144

@[expose] public section

open R144 R144.Actual Set MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate

-- Independent actual probability statement: double integral over all Borel
-- probabilities on a compact subset, not an abstract scalar energy model.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    (E : Set (Ball H)) (hE : IsCompact E) (hne : E.Nonempty) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧
      (∀ τ : Measure E, IsProbabilityMeasure τ →
        (∫ x : E, ∫ y : E,(K x.val.val y.val.val).re ∂ν ∂ν) ≤
          (∫ x : E, ∫ y : E,(K x.val.val y.val.val).re ∂τ ∂τ)) ∧
      probabilityCapacity E=(∫ x : E, ∫ y : E,(K x.val.val y.val.val).re ∂ν ∂ν)⁻¹ := by
  obtain ⟨ν,hν,hmin,hcap⟩ := actual_probability_minimum hE hne
  exact ⟨ν,hν,fun τ hτ=>hmin.2 ⟨τ,hτ,rfl⟩,hcap⟩

-- Independently expanded paper's extended norm ratio and compact capacity.
-- The capacity uses the actual Borel probability double integral and
-- actual minima exist by the preceding theorem.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    (μ : Measure (Ball H)) [IsFiniteMeasure μ] :
    let B := ⨆ E : {E : Set (Ball H) // IsCompact E ∧ E.Nonempty},
      μ E.val / ENNReal.ofReal ((sInf {t : ℝ | ∃ ν : Measure E.val,
        IsProbabilityMeasure ν ∧ t=∫ x : E.val,∫ y : E.val,(K x.val.val y.val.val).re ∂ν ∂ν})⁻¹)
    let N := ⨆ f : DruryHilbert H,
      (∫⁻ x,ENNReal.ofReal (‖⟪kernelVector x,f⟫_ℂ‖^2) ∂μ)/ENNReal.ofReal (‖f‖^2)
    B≤N ∧ N≤17286*B := by
  classical
  have hB : capacityConstant μ =
      ⨆ E : {E : Set (Ball H) // IsCompact E ∧ E.Nonempty},
        μ E.val / ENNReal.ofReal ((sInf {t : ℝ | ∃ ν : Measure E.val,
          IsProbabilityMeasure ν ∧ t=∫ x : E.val,∫ y : E.val,(K x.val.val y.val.val).re ∂ν ∂ν})⁻¹) := by
    unfold capacityConstant
    apply iSup_congr
    intro E
    simp only [probabilityCapacity,if_pos E.prop.2,energySet,probEnergy,R]
  have h := actual_R144_main μ
  rw [hB] at h
  exact h

#check K_quadratic_real_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json
#check kernelVector_inner
-- Auxiliary axiom audit in scripts/auxiliary.json
#check druryEval_injective
-- Auxiliary axiom audit in scripts/auxiliary.json
#check kernelVector_continuous
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_atomic_weak_max
-- Auxiliary axiom audit in scripts/auxiliary.json
#check finite_equilibrium
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_probability_energy
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_capacity_eq_hull
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_probability_minimum
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_dyadic_capacity
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_complex_embedding
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_capacity_necessary
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actual_R144_main
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actualEmbeddingMap_ae_eval
-- Auxiliary axiom audit in scripts/auxiliary.json
#check actualEmbeddingMap_norm_sq
-- Auxiliary axiom audit in scripts/auxiliary.json
#check paper_orientation_norm
-- Auxiliary axiom audit in scripts/auxiliary.json
