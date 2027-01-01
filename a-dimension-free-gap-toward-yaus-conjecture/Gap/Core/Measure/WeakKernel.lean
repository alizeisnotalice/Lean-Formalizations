module
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Passing from weak measurability to a probability kernel -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace YauGap

theorem measurable_law_of_weak {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MetricSpace Y] [BorelSpace Y] (μ : X → Measure Y) [∀ x, IsProbabilityMeasure (μ x)]
    (hw : ∀ f : Y → ℝ, Continuous f → Measurable (fun x => ∫ y, f y ∂μ x)) :
    Measurable μ := by
  refine Measurable.measure_of_isPiSystem
    ((BorelSpace.measurable_eq (X := Y)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed ?_ ?_
  · intro S hS
    change IsClosed S at hS
    let δ := fun j : ℕ => (1:ℝ)/(j+1)
    have hd : ∀ j, 0 < δ j := fun j => by unfold δ; positivity
    have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let F := fun (j : ℕ) (x : X) => ∫ y, (thickenedIndicator (hd j) S y : ℝ) ∂μ x
    have hm : StronglyMeasurable (fun x => (μ x).real S) := by
      apply stronglyMeasurable_of_tendsto (f := F) atTop
      · intro j
        exact (hw _ ((NNReal.continuous_coe).comp (thickenedIndicator (hd j) S).continuous)).stronglyMeasurable
      · rw [tendsto_pi_nhds]
        exact fun x => tendsto_integral_thickenedIndicator_of_isClosed (μ x) hS hd ht
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hm.measurable.ennreal_ofReal
  · simp

end YauGap
