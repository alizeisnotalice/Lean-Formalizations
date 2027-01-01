module

public import Gap.Angular.W16MellinJensen

open MeasureTheory Filter Set InnerProductSpace
open scoped InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

variable {ι X : Type*} [MeasurableSpace X]

/-- A finite positive superposition passes through the absolute
product-measure bound for the Pareto averaging. -/
theorem common_mellin_positive_sum (I : Finset ι) (c : ι → ℝ) (ν : Measure X) [SFinite ν]
    (hc : ∀ i ∈ I, 0 ≤ c i) {f : ι → ℝ → X → ℝ} (hf : ∀ i ∈ I, Measurable (Function.uncurry (f i)))
    (B : ι → ℝ)
    (hI : ∀ i ∈ I, Integrable (fun z : ℝ×X ↦ (96/z.1^97)*|f i z.1 z.2|)
      ((volume.restrict (Ioi (1:ℝ))).prod ν))
    (hB : ∀ i ∈ I, (∫ z : ℝ×X,(96/z.1^97)*|f i z.1 z.2| ∂(volume.restrict (Ioi (1:ℝ))).prod ν) ≤ B i) :
    let F z x := ∑ i ∈ I,c i*f i z x
    let μ := volume.restrict (Ioi (1:ℝ))
    Measurable (Function.uncurry F) ∧
    Integrable (fun z : ℝ×X ↦ (96/z.1^97)*|F z.1 z.2|) (μ.prod ν) ∧
    (∫ z : ℝ×X,(96/z.1^97)*|F z.1 z.2| ∂μ.prod ν) ≤ ∑ i ∈ I,c i*B i := by
  intro F μ
  let p (z : ℝ×X) := 96/z.1^97
  let G (i : ι) (z : ℝ×X) := p z*|f i z.1 z.2|
  have hF : Measurable (Function.uncurry F) :=
    Finset.measurable_sum I fun i hi ↦ (hf i hi).const_mul _
  have hp : Measurable p := measurable_const.div (measurable_fst.pow_const 97)
  have hZe : ∀ᵐ z ∂μ, 1 < z := ae_restrict_mem measurableSet_Ioi
  have hZ : ∀ᵐ z ∂μ.prod ν, 1 < z.1 := (Measure.ae_prod_iff_ae_ae
    (measurableSet_lt measurable_const measurable_fst)).2 (hZe.mono fun z hz ↦ ae_of_all _ fun _ ↦ hz)
  let R (z : ℝ×X) := p z*|F z.1 z.2|
  let S (z : ℝ×X) := ∑ i ∈ I,c i*G i z
  have hDom : ∀ᵐ z ∂μ.prod ν, 0 ≤ R z ∧ R z ≤ S z := by
    filter_upwards [hZ] with z hz
    have hpz : 0 ≤ p z := by unfold p; have := zero_lt_one.trans hz; positivity
    refine ⟨mul_nonneg hpz (abs_nonneg _),?_⟩
    unfold R S F G
    rw [show (∑ i ∈ I,c i*(p z*|f i z.1 z.2|)) = p z*(∑ i ∈ I,c i*|f i z.1 z.2|) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    apply mul_le_mul_of_nonneg_left _ hpz
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun i hi ↦ by rw [abs_mul,abs_of_nonneg (hc i hi)])
  have hS : Integrable S (μ.prod ν) := integrable_finsetSum _ fun i hi ↦ (hI i hi).const_mul _
  have hR : Integrable R (μ.prod ν) := hS.mono'
    (hp.mul (continuous_abs.measurable.comp hF)).aestronglyMeasurable
    (hDom.mono fun z hz ↦ by rw [Real.norm_of_nonneg hz.1]; exact hz.2)
  refine ⟨hF,hR,(integral_mono_ae hR hS (hDom.mono fun _ hz ↦ hz.2)).trans ?_⟩
  unfold S
  rw [integral_finsetSum _ fun i hi ↦ (hI i hi).const_mul (c i)]
  exact Finset.sum_le_sum fun i hi ↦ by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB i hi) (hc i hi)

end YauGap.Geometry
