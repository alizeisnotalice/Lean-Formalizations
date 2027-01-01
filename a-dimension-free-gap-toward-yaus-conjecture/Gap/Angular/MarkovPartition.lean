module

public import Gap.Angular.DyadicMarkovTable
public import Gap.Angular.MarkovMaskBounds

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap

open YauGap.Selection

variable {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype ι] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ι}

/-- The L² indicator of one fiber of a measurable finite partition. -/
noncomputable def partitionIndicatorLp (hf : Measurable f) (i : ι) : Lp ℝ 2 μ :=
  indicatorConstLp 2 ((hf (measurableSet_singleton i)).nullMeasurableSet)
    (measure_ne_top μ _) 1

omit [Fintype ι] in
theorem partitionIndicatorLp_ae (hf : Measurable f) (i : ι) :
    (partitionIndicatorLp (μ := μ) hf i : X → ℝ) =ᵐ[μ] (f ⁻¹' {i}).indicator (fun _ ↦ 1) :=
  indicatorConstLp_coeFn

/-- Lift any finite label array to the actual L² space of the partition. -/
noncomputable def partitionArrayLp (hf : Measurable f) (a : ι → ℝ) : Lp ℝ 2 μ :=
  ∑ i, a i • partitionIndicatorLp hf i

theorem partitionArrayLp_ae (hf : Measurable f) (a : ι → ℝ) :
    (partitionArrayLp (μ := μ) hf a : X → ℝ) =ᵐ[μ] a ∘ f := by
  classical
  let e := partitionIndicatorLp (μ := μ) hf
  have hI : ∀ᵐ x ∂μ, ∀ i, e i x = (f ⁻¹' {i}).indicator (fun _ ↦ 1 : X → ℝ) x :=
    ae_all_iff.mpr (partitionIndicatorLp_ae hf)
  have hS : ∀ᵐ x ∂μ, ∀ i, (a i • e i : Lp ℝ 2 μ) x = a i * e i x :=
    ae_all_iff.mpr (fun i ↦ (Lp.coeFn_smul (a i) (e i)).mono (fun _ hx ↦ hx))
  unfold partitionArrayLp
  filter_upwards [YauGap.Selection.lp_finset_sum_ae Finset.univ (fun i ↦ a i • e i),hI,hS] with x hQ hE hA
  rw [hQ]
  change (∑ i, (a i • e i : Lp ℝ 2 μ) x) = a (f x)
  simp only [hA,hE]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro i _ hi
    have he : x ∉ f ⁻¹' ({i} : Set ι) := fun hx ↦ hi (Set.mem_singleton_iff.mp hx).symm
    rw [Set.indicator_of_notMem he,mul_zero]
  · simp

theorem partitionIndicator_total (hf : Measurable f) :
    (∑ i, partitionIndicatorLp (μ := μ) hf i) = lpOne μ := by
  apply Lp.ext
  have h := partitionArrayLp_ae (μ := μ) hf (fun _ ↦ 1)
  unfold partitionArrayLp at h
  simpa only [one_smul,Function.comp_def] using h.trans (lpOne_ae μ).symm

theorem partitionArrayLp_normSq (hf : Measurable f) (a : ι → ℝ) :
    ‖partitionArrayLp (μ := μ) hf a‖^2 = ∑ i, μ.real (f ⁻¹' {i}) * (a i)^2 := by
  classical
  let B (i : ι) := f ⁻¹' ({i} : Set ι)
  have hB (i : ι) : MeasurableSet (B i) := hf (measurableSet_singleton i)
  rw [Selection.lp_norm_sq_eq_of_ae _ _ (partitionArrayLp_ae hf a)]
  have hEq (x : X) : ‖(a ∘ f) x‖^2 = ∑ i, (B i).indicator (fun _ ↦ (a i)^2) x := by
    rw [Finset.sum_eq_single (f x)]
    · have hx : x ∈ B (f x) := Set.mem_singleton_self _
      rw [Set.indicator_of_mem hx]
      simp only [Function.comp_apply,Real.norm_eq_abs,sq_abs]
    · intro i _ hi
      have he : x ∉ B i := fun hx ↦ hi (Set.mem_singleton_iff.mp hx).symm
      exact Set.indicator_of_notMem he (fun _ : X ↦ (a i)^2)
    · simp
  simp only [hEq]
  rw [integral_finsetSum _ (fun i _ ↦ (integrable_const ((a i)^2)).indicator (hB i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (hB i),integral_const]
  simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul,B]

theorem partitionTable_pairing (hf : Measurable f)
    (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (a b : ι → ℝ) :
    let K i j := ⟪partitionIndicatorLp hf i, P (partitionIndicatorLp hf j)⟫_ℝ
    ⟪partitionArrayLp hf a, P (partitionArrayLp hf b)⟫_ℝ = markovTablePair K a b := by
  unfold partitionArrayLp markovTablePair
  dsimp only
  rw [map_sum,sum_inner]
  simp only [inner_sum,map_smul,real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end YauGap
