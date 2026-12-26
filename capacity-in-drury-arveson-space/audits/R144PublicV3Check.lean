module

public import R144

@[expose] public section

open R144 R144.Actual MeasureTheory Set Complex
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate

-- Re-express the complete literal kernel comparison without assuming
-- anything about an abstract embedding constant.
example {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace.SeparableSpace H] (μ:Measure (Ball H)) :
    let C : ℝ≥0∞ := ⨆ f:RealKernelHilbert H,
      (∫⁻ x,ENNReal.ofReal (‖⟪rKernelVector x,f⟫_ℂ‖^2) ∂μ)/
        ENNReal.ofReal (‖f‖^2)
    let N : ℝ≥0∞ := ⨆ f:DruryHilbert H,
      (∫⁻ x,ENNReal.ofReal (‖⟪kernelVector x,f⟫_ℂ‖^2) ∂μ)/
        ENNReal.ofReal (‖f‖^2)
    C≤N ∧ N≤2*C :=
  (actual_lemma_2_1 μ).2.2

-- Real-part quadratic form exactly a real nonnegative complex number.
example {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι:Type*} [Fintype ι] (x:ι→Ball H) (c:ι→ℂ) :
    (∑ i,∑ j,conj (c i)*c j*(R (x i).val (x j).val:ℂ)) =
      ((‖∑ i,c i•rKernelVector (x i)‖^2:ℝ):ℂ) :=
  actual_R_gram_identity x c

-- Actual compact complex measure charge (no density hypotheses).
example {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    (E:Set (Ball H)) (hE:IsCompact E) (ν:ComplexMeasure E) :
    (‖∫ z:E,complexDensity ν z•rKernelVector z.val ∂complexDom ν‖^2:ℂ)=
    ∫ x:E,∫ y:E,conj (complexDensity ν x)*complexDensity ν y*
      (R x.val.val y.val.val:ℂ) ∂complexDom ν ∂complexDom ν :=
  actual_complex_R_energy hE ν

-- Arbitrary actual finite compact measures, not only atomic measures.
example {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    (F:Set (Ball H)) (hF:IsCompact F)
    (lam:Measure (Ball H)) [IsFiniteMeasure lam] (hsupp:lam Fᶜ=0)
    (hU:∀ x∈F,(∫ z,R x.val z.val ∂lam)≤1) (x:Ball H) :
    (∀ s:ℝ,0<s→lam.real {z|Δ x.val z.val<s}≤81*s) ∧
    (∫ z,R x.val z.val ∂lam)≤1440 :=
  ⟨fun _ hs=>actual_measure_box hF lam hsupp hU x hs,
    actual_measure_maximum hF lam hsupp hU x⟩

-- Literal finite family, every compact level set of an arbitrary element
-- of the actual complex RKHS, exact public constant.
example {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    (J:Finset ℤ) (f:RealKernelHilbert H) (E:ℤ→Set (Ball H))
    (hc:∀ j∈J,IsCompact (E j)) (he:∀ j∈J,∀ x∈E j,(2:ℝ)^j≤‖⟪rKernelVector x,f⟫_ℂ‖):
    ∑ j∈J,(4:ℝ)^j*probabilityCapacity (E j)≤2881*‖f‖^2 :=
  actual_r_strong_capacity J f E hc he

#check R_quadratic_real_nonneg
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_R_gram_identity
-- Auxiliary axiom audit in scripts/auxiliary.json

#check RK_average
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rKernelVector_inner
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rKernelEval_reproduces
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rKernelEval_injective
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rKernelVector_continuous
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rKernel_norm_identity
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rKernelEval_average
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rKernelEval_adjoint
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_R_bound_from_D
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_D_bound_from_R
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_lemma_2_1
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rEmbeddingMap_ae_eval
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rEmbeddingMap_norm_sq
-- Auxiliary axiom audit in scripts/auxiliary.json

#check probabilityCapacity_le_two
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_atomic_probability_energy_approx
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_complex_measure_density
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_complex_measure_set_integral
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_conjugate_measure_apply
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_ambient_complex_measure_representation
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_complex_R_energy
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_complex_K_energy
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_double_inner_integral
-- Auxiliary axiom audit in scripts/auxiliary.json

#check compact_charge_approx
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_geometry_lemma
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_measure_box_subtype
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_measure_maximum_subtype
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_measure_box
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_measure_maximum
-- Auxiliary axiom audit in scripts/auxiliary.json

#check minimizing_probability_projection
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_equilibrium_measure
-- Auxiliary axiom audit in scripts/auxiliary.json

#check chargeEnergy_identity
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rChargeEnergy_identity
-- Auxiliary axiom audit in scripts/auxiliary.json

#check rChargeEnergy_eq_D
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_r_dyadic_hull
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_r_strong_capacity
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_R144_main
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actual_probability_minimum
-- Auxiliary axiom audit in scripts/auxiliary.json

#check actualEmbeddingMap_norm_sq
-- Auxiliary axiom audit in scripts/auxiliary.json
