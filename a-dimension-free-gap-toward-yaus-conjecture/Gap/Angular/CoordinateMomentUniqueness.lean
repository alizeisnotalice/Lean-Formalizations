module

public import Gap.Angular.TensorPowers
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory Set
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

@[expose] public section

namespace YauGap

variable {X J : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

private noncomputable def probabilityExpectationCLM (μ : Measure X) [IsProbabilityMeasure μ] :
    C(X,ℝ) →L[ℝ] ℝ := by
  let L : C(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f g ↦ integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f ↦ integral_smul c f }
  exact L.mkContinuous 1 <| fun f ↦ (norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall f.norm_coe_le_norm)).trans_eq (by simp)

theorem probability_eq_of_coordinate_products [HasOuterApproxClosed X]
    (coord : J → C(X,ℝ))
    (hsep : ∀ x y : X, x ≠ y → ∃ j, coord j x ≠ coord j y)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprod : ∀ k (labels : Fin k → J),
      (∫ x, ∏ j, coord (labels j) x ∂μ) = ∫ x, ∏ j, coord (labels j) x ∂ν) :
    μ = ν := by
  classical
  let A := Algebra.adjoin ℝ (Set.range coord)
  have hA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨j, hj⟩ := hsep x y hxy
    exact ⟨⇑(coord j), ⟨coord j, Algebra.subset_adjoin (Set.mem_range_self j), rfl⟩, hj⟩
  let M := probabilityExpectationCLM μ
  let N := probabilityExpectationCLM ν
  have hM (f : C(X,ℝ)) : M f = ∫ x, f x ∂μ := rfl
  have hN (f : C(X,ℝ)) : N f = ∫ x, f x ∂ν := rfl
  have hb : ∀ f ∈ Submonoid.closure (Set.range coord), M f = N f := by
    intro f hf
    obtain ⟨l, hl, hlf⟩ := Submonoid.exists_list_of_mem_closure hf
    have he (j : Fin l.length) : ∃ i, coord i = l.get j := hl (l.get j) (List.get_mem l j)
    choose labels hlabels using he
    have hf' : f = ∏ j, coord (labels j) := by
      rw [← hlf, ← List.prod_ofFn]
      simp only [hlabels, List.ofFn_get]
    rw [hf', hM, hN]
    simpa only [prod_apply] using hprod l.length labels
  have hbase (f : C(X,ℝ)) (hf : f ∈ A) : M f = N f := by
    have hf' : f ∈ A.toSubmodule := hf
    unfold A at hf'
    rw [Algebra.adjoin_eq_span] at hf'
    clear hf
    induction hf' using Submodule.span_induction with
    | mem x hx => exact hb x hx
    | zero => simp
    | add x y hx hy hix hiy => simp [hix, hiy]
    | smul a x hx ih => simp [ih]
  have hClosed : IsClosed {f : C(X,ℝ) | M f = N f} :=
    isClosed_eq M.continuous N.continuous
  have hdense : closure (A : Set C(X,ℝ)) = Set.univ := by
    change (A.topologicalClosure : Set C(X,ℝ)) = _
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA]
    rfl
  have hAll := closure_minimal (fun f hf ↦ hbase f hf) hClosed
  rw [hdense] at hAll
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact hAll (by trivial : f.toContinuousMap ∈ Set.univ)

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [Fintype ι] [DecidableEq ι]

/-- All finite coordinate tensors separate probabilities on the actual
compact Hilbert-space rotation group. -/
theorem rotation_probability_eq_of_moments (b : OrthonormalBasis ι ℝ H)
    (μ ν : Measure (unitary (H →L[ℝ] H))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmom : ∀ k, (∫ g, rotationMomentRepresentation b k g ∂μ) =
      ∫ g, rotationMomentRepresentation b k g ∂ν) : μ = ν := by
  let coord (i : ι × ι) : C(unitary (H →L[ℝ] H),ℝ) :=
    ⟨fun g ↦ rotationMatrixHom b g i.1 i.2, (continuous_rotationMatrixHom b).matrix_elem _ _⟩
  apply probability_eq_of_coordinate_products coord (μ := μ) (ν := ν)
  · intro g h hne
    by_contra h'
    push Not at h'
    apply hne
    apply Subtype.ext
    apply ContinuousLinearMap.coe_inj.mp
    apply (LinearMap.toMatrixAlgEquiv b.toBasis).injective
    ext i j
    exact h' (i,j)
  · intro k labels
    let row : Fin k → ι := fun i ↦ (labels i).1
    let col : Fin k → ι := fun i ↦ (labels i).2
    let ev : Matrix (Fin k → ι) (Fin k → ι) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M row col
        map_add' := by intros; rfl
        map_smul' := by intros; rfl
        cont := continuous_id.matrix_elem row col }
    have hiμ : Integrable (fun g ↦ rotationMomentRepresentation b k g) μ :=
      (continuous_rotationMomentRepresentation b k).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hiν : Integrable (fun g ↦ rotationMomentRepresentation b k g) ν :=
      (continuous_rotationMomentRepresentation b k).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h := congrArg ev (hmom k)
    rw [← ev.integral_comp_comm hiμ, ← ev.integral_comp_comm hiν] at h
    exact h

end YauGap
