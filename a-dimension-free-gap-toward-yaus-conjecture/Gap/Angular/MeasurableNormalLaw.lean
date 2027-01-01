module

public import Gap.Angular.PositivePivot
public import Gap.Core.Round

open InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace X] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

noncomputable def firstNonzeroColumn : List (X → H) → X → H
  | [], _ => 0
  | f :: fs, x => open Classical in if f x = 0 then firstNonzeroColumn fs x else f x

omit [InnerProductSpace ℝ H] [MeasurableSpace X] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
theorem firstNonzeroColumn_of_exists (fs : List (X → H)) (x : X)
    (h : ∃ f ∈ fs, f x ≠ 0) :
    ∃ f ∈ fs, f x ≠ 0 ∧ firstNonzeroColumn fs x = f x := by
  classical
  induction fs with
  | nil => simp at h
  | cons f fs ih =>
      by_cases hf : f x = 0
      · obtain ⟨g, hg, hne, hfirst⟩ := ih (by
          obtain ⟨g, hg, hne⟩ := h
          rcases List.mem_cons.mp hg with rfl | hg
          · exact (hne hf).elim
          · exact ⟨g, hg, hne⟩)
        exact ⟨g, List.mem_cons_of_mem _ hg, hne, by simpa [firstNonzeroColumn, hf] using hfirst⟩
      · exact ⟨f, by simp, hf, by simp [firstNonzeroColumn, hf]⟩

omit [InnerProductSpace ℝ H] in
theorem measurable_firstNonzeroColumn (fs : List (X → H))
    (hf : ∀ f ∈ fs, Measurable f) : Measurable (firstNonzeroColumn fs) := by
  classical
  induction fs with
  | nil => exact measurable_const
  | cons f fs ih =>
      have hm := hf f (by simp)
      have ht := ih (fun g hg ↦ hf g (List.mem_cons_of_mem _ hg))
      exact ht.piecewise (measurableSet_eq_fun hm measurable_const) hm

theorem measurable_columnDirection {u : X → H} (hu : Measurable u) :
    Measurable (fun x ↦ columnDirection (u x)) :=
  hu.norm.inv.smul hu

variable [SecondCountableTopology (H →L[ℝ] H)] [FiniteDimensional ℝ H]

/-- Measurable weights and directions of a finite normal-sampling law for a
measurable positive trace-one stress. Zero-weight labels are filled with a
measurably selected nonzero tangent column. -/
theorem measurable_normal_sampling {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ H)
    {B : X → H →L[ℝ] H} {x : X → H}
    (hm : Measurable B) (hB : ∀ a, (B a).IsPositive)
    (hx : ∀ a, B a (x a) = 0) (htr : ∀ a, LinearMap.trace ℝ H (B a).toLinearMap = 1) :
    ∃ (p : X → Fin d → ℝ) (ν : X → Fin d → H),
      (∀ i, Measurable (p · i) ∧ Measurable (ν · i)) ∧
      ∀ a, (∀ i, 0 ≤ p a i) ∧ (∑ i, p a i) = 1 ∧
        (∀ i, ‖ν a i‖ = 1 ∧ ⟪x a, ν a i⟫ = 0) ∧
        (∑ i, p a i • rankOne ℝ (ν a i) (ν a i)) = B a := by
  classical
  let col : Fin d → X → H := fun i a ↦ choleskyColumn b (B a) i
  let cdefault := firstNonzeroColumn (List.ofFn col)
  let direction : X → Fin d → H := fun a i ↦
    if col i a = 0 then columnDirection (cdefault a) else columnDirection (col i a)
  have hcol (i) : Measurable (col i) := measurable_choleskyColumn b hm i
  have hdm : Measurable cdefault := measurable_firstNonzeroColumn _ (fun f hf ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact hcol i)
  refine ⟨fun a i ↦ columnWeight (col i a), direction, ?_, ?_⟩
  · intro i
    refine ⟨(hcol i).norm.pow_const 2, ?_⟩
    have hm₁ := measurable_columnDirection hdm
    have hm₂ := measurable_columnDirection (hcol i)
    exact hm₁.piecewise (measurableSet_eq_fun (hcol i) measurable_const) hm₂
  · intro a
    have hfac := choleskyColumn_factorization b (hB a)
    change B a = ∑ i, rankOne ℝ (col i a) (col i a) at hfac
    have hsum := sum_columnWeight (fun i ↦ col i a) (B a) hfac (htr a)
    have hne : ∃ i, col i a ≠ 0 := by
      by_contra h
      push Not at h
      simp [h, columnWeight] at hsum
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨f, hf, hne, hdef⟩ := firstNonzeroColumn_of_exists (List.ofFn col) a
      ⟨col i₀, List.mem_ofFn.mpr ⟨i₀, rfl⟩, hi₀⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
    change cdefault a = col j a at hdef
    refine ⟨fun _ ↦ sq_nonneg _, hsum, ?_, ?_⟩
    · intro i
      dsimp only [direction]
      split
      · rw [hdef]
        exact ⟨columnDirection_norm hne, column_tangent (fun i ↦ col i a) hfac (hx a) j⟩
      · exact ⟨columnDirection_norm ‹_›, column_tangent (fun i ↦ col i a) hfac (hx a) i⟩
    · calc
        _ = ∑ i, rankOne ℝ (col i a) (col i a) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [direction]
          split
          · simp [‹col i a = 0›, columnWeight]
          · exact columnWeight_rankOne (col i a)
        _ = _ := hfac.symm

section Round

variable {n : ℕ}

theorem proj_apply_radial_zero (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    proj x x = 0 := by
  have hh : ⟪x, x⟫ = (n : ℝ) := by rw [real_inner_self_eq_norm_sq, hx, Real.sq_sqrt (by positivity)]
  rw [proj_apply, hh, smul_smul, inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0),
    one_smul, sub_self]

theorem complement_positive_of_admissible (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {A₀ : End n} (hA : Admissible x A₀) :
    (proj x - A₀).IsPositive := by
  have hsym := hA.2.1
  have hProjSym : (proj x).IsSymmetric := by
    intro u v
    change ⟪proj x u, v⟫ = ⟪u, proj x v⟫
    simp only [proj_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x u]
    ring
  refine (ContinuousLinearMap.isPositive_iff _).2 ⟨hProjSym.sub hsym, fun z ↦ ?_⟩
  have hdecomp : z = proj x z + (n : ℝ)⁻¹ • (⟪x, z⟫ • x) := by rw [proj_apply, sub_add_cancel]
  have hAproj : A₀ (proj x z) = A₀ z := by simp [proj_apply, map_sub, map_smul, hA.1]
  have hAz : ⟪A₀ z, x⟫ = 0 := by rw [hsym, hA.1, inner_zero_right]
  have hPz : ⟪proj x z, x⟫ = 0 := by
    change ⟪(proj x).toLinearMap z, x⟫ = 0
    rw [hProjSym]
    change ⟪z, proj x x⟫ = 0
    rw [proj_apply_radial_zero hn hx, inner_zero_right]
  have hnorm : ⟪proj x z, z⟫ = ‖proj x z‖ ^ 2 := by
    nth_rw 2 [hdecomp]
    simp only [inner_add_right, real_inner_smul_right, hPz, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have henergy : ⟪A₀ z, z⟫ = ⟪A₀ (proj x z), proj x z⟫ := by
    rw [hAproj]
    nth_rw 2 [hdecomp]
    simp only [inner_add_right, real_inner_smul_right, hAz, mul_zero, add_zero]
  change 0 ≤ ⟪proj x z - A₀ z, z⟫
  rw [inner_sub_left, hnorm, henergy]
  exact sub_nonneg.mpr (hA.2.2.2.1 (proj x z))

theorem trace_complement_of_admissible (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {A₀ : End n} (hA : Admissible x A₀) :
    LinearMap.trace ℝ (Amb n) (proj x - A₀).toLinearMap = 1 := by
  have hi : LinearMap.trace ℝ (Amb n) (ContinuousLinearMap.id ℝ (Amb n)).toLinearMap =
      (n : ℝ) + 2 := by
    simp [Amb, E]
  have hr : (innerSL ℝ x).smulRight x = rankOne ℝ x x := rfl
  have ht : LinearMap.trace ℝ (Amb n) (rankOne ℝ x x).toLinearMap = n := by
    rw [trace_rankOne, real_inner_self_eq_norm_sq, hx, Real.sq_sqrt (by positivity)]
  change LinearMap.trace ℝ (Amb n)
    ((ContinuousLinearMap.id ℝ (Amb n)).toLinearMap -
      (n : ℝ)⁻¹ • ((innerSL ℝ x).smulRight x).toLinearMap - A₀.toLinearMap) = 1
  rw [hr, map_sub, map_sub, map_smul, hi, ht, hA.2.2.2.2, smul_eq_mul,
    inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0)]
  ring

theorem continuous_complement {A : Amb n → End n} (hA : Continuous A) :
    Continuous (complement A) := by
  have hr : Continuous (fun x : Amb n ↦ rankOne ℝ x x) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Amb n) (F := Amb n)).continuous.comp
      ((innerSL ℝ (E := Amb n)).continuous.prodMk continuous_id)
  exact (continuous_const.sub (hr.const_smul ((n : ℝ)⁻¹))).sub hA

/-- The actual smoothed stress of the paper has a measurable normal law with
at most `n+2` labels. Its second moment is the complementary tangent
endomorphism, with no radial component. -/
theorem smoothPair_normal_sampling {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (h : SmoothPair ρ A) :
    ∃ (p : {x : Amb n // ‖x‖ = Real.sqrt n} → Fin (n+2) → ℝ)
      (ν : {x : Amb n // ‖x‖ = Real.sqrt n} → Fin (n+2) → Amb n),
      (∀ i, Measurable (p · i) ∧ Measurable (ν · i)) ∧
      ∀ a, (∀ i, 0 ≤ p a i) ∧ (∑ i, p a i) = 1 ∧
        (∀ i, ‖ν a i‖ = 1 ∧ ⟪a.val, ν a i⟫ = 0) ∧
        (∑ i, p a i • rankOne ℝ (ν a i) (ν a i)) = complement A a.val := by
  apply measurable_normal_sampling (EuclideanSpace.basisFun (Fin (n+2)) ℝ)
  · exact (continuous_complement h.2.1.continuous).measurable.comp measurable_subtypeVal
  · intro a
    exact complement_positive_of_admissible hn a.property (h.2.2.2 a.val a.property).2.1
  · intro a
    change proj a.val a.val - A a.val a.val = 0
    rw [proj_apply_radial_zero hn a.property, (h.2.2.2 a.val a.property).2.1.1, sub_zero]
  · intro a
    exact trace_complement_of_admissible hn a.property (h.2.2.2 a.val a.property).2.1

end Round

end YauGap
