module
public import R587.ActualTracialVNColumn
public import R587.ActualOrthogonalToeplitzIntegral
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory
open scoped Topology ENNReal ComplexInnerProductSpace CStarAlgebra ComplexOrder
universe u v
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {k:ℕ}

/-- True L²-field infinity endpoint in the canonical physical finite
tracial VN realization. Finite L∞ RHS means precisely that almost
every L² vector is the column of an actual bounded algebra element
of norm at most C. No strong measurability in the operator norm.

The selected operator fields need not be norm-Bochner measurable;
the result is the genuine matrix over the original algebra and the
actual compressed action on the finite Hilbert direct sum. -/
theorem actual_tracial_weak_toeplitz_infinity
    (M:VonNeumannAlgebra H)(τ:ComplexTracialState (VNAlgebraType M))(ξ:H)
    (hτ:∀a:VNAlgebraType M,τ.complexTrace a=⟪ξ,a.val ξ⟫)
    (Z:Circle→H)(hZ:AEStronglyMeasurable Z circleProbability){C:ℝ}(hC:0≤C)
    (hB:∀ᵐz∂circleProbability,∃a:VNAlgebraType M,‖a‖≤C ∧ a.val ξ=Z z):
    ∃ A:Fin k→Fin k→VNAlgebraType M,∃ T:BlockHilbert H k→L[ℂ]BlockHilbert H k,
      (∀i j:Fin k,(A i j).val ξ=
        ∫z,circleMode ((j:ℤ)-(i:ℤ)) z•Z z ∂circleProbability) ∧
      (∀(x:BlockHilbert H k)(i:Fin k),T x i=∑j:Fin k,(A i j).val (x j)) ∧ ‖T‖≤C:=by
  classical
  let P:=fun z:Circle=>∃a:VNAlgebraType M,‖a‖≤C ∧ a.val ξ=Z z
  let F₀:=fun z:Circle=>if h:P z then Classical.choose h else (0:VNAlgebraType M)
  let F:=fun z:Circle=>(F₀ z).val
  have hFM:∀ᵐz∂circleProbability,F z∈M:=Eventually.of_forall (fun z=>(F₀ z).property)
  have hProp:∀ᵐz∂circleProbability,‖F z‖≤C ∧ F z ξ=Z z:=by
    filter_upwards [hB] with z hz
    have hP:P z:=hz
    change ‖(F₀ z).val‖≤C ∧ (F₀ z).val ξ=Z z
    rw [show F₀ z=Classical.choose hP from dif_pos hP]
    exact Classical.choose_spec hP
  have hFB:∀ᵐz∂circleProbability,‖F z‖≤C:=hProp.mono (fun z hz=>hz.1)
  have hFcol:AEStronglyMeasurable (fun z=>F z ξ) circleProbability:=
    hZ.congr (hProp.mono (fun z hz=>hz.2.symm))
  have hCyc:=commutant_cyclic_of_separating M ξ (traceVector_separating M τ ξ hτ)
  have hF:=vectorMeasurable_of_cyclic_column M circleProbability ξ hCyc F hFM hFcol
  let A:=fun i j:Fin k=> (⟨weakToeplitzEntry F hF hFB i j,weakToeplitzEntry_mem M F hF hFB hFM i j⟩:VNAlgebraType M)
  refine ⟨A,weakToeplitzOperator F hF hC hFB,?_,?_,weakToeplitzOperator_contract F hF hC hFB⟩
  · intro i j
    change weakToeplitzEntry F hF hFB i j ξ=_
    rw [weakToeplitzEntry_apply]
    apply integral_congr_ae
    filter_upwards [hProp] with z hz
    rw [hz.2]
  · intro x i
    exact blockLM_apply _ x i

/-- The underlying orthogonal L² field is strongly measurable by its
genuine countable Hilbert expansion (not in the operator norm). -/
theorem orthogonal_circle_field_measurable {ι:Type v}[Countable ι]
    (X:ι→H)(r:ι→ℤ)(Z:Circle→H)
    (hZ:∀z:Circle,HasSum (fun g=>circleMode (r g) z•X g) (Z z)):
    AEStronglyMeasurable Z circleProbability:=by
  classical
  apply aestronglyMeasurable_of_tendsto_ae (atTop:Filter (Finset ι))
    (f:=fun s z=>∑g∈s,circleMode (r g) z•X g)
  · intro s
    exact (show Continuous (fun z:Circle=>∑g∈s,circleMode (r g) z•X g) from by fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall hZ

/-- Localized endpoint as in the original two time sets: the field
can be unbounded outside S; only its actual restriction must have
finite operator norm. -/
theorem paperLemma5_1_weak_infinity
    (M:VonNeumannAlgebra H)(τ:ComplexTracialState (VNAlgebraType M))(ξ:H)
    (hτ:∀a:VNAlgebraType M,τ.complexTrace a=⟪ξ,a.val ξ⟫)
    {ι:Type v}[Countable ι](X:ι→H)(r:ι→ℤ)(Z:Circle→H)
    (hZ:∀z:Circle,HasSum (fun g=>circleMode (r g) z•X g) (Z z))
    (S:Set Circle)(hS:MeasurableSet S){C:ℝ}(hC:0≤C)
    (hB:∀ᵐz∂circleProbability,∃a:VNAlgebraType M,‖a‖≤C ∧ a.val ξ=S.indicator Z z):
    ∃ A:Fin k→Fin k→VNAlgebraType M,∃ T:BlockHilbert H k→L[ℂ]BlockHilbert H k,
      (∀i j:Fin k,(A i j).val ξ=
        ∫z,circleMode ((j:ℤ)-(i:ℤ)) z•S.indicator Z z ∂circleProbability) ∧
      (∀(x:BlockHilbert H k)(i:Fin k),T x i=∑j:Fin k,(A i j).val (x j)) ∧ ‖T‖≤C:=
  actual_tracial_weak_toeplitz_infinity M τ ξ hτ (S.indicator Z)
    ((orthogonal_circle_field_measurable X r Z hZ).indicator hS) hC hB

end R587
