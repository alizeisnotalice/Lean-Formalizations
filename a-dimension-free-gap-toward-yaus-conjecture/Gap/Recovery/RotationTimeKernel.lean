module

public import Gap.Recovery.VectorHeatContinuity
public import Gap.Core.Smoothing.Parameters
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Measurable one-parameter Haar heat and its true time mixtures -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry ProbabilityTheory
open scoped ContDiff Topology Interval ENNReal

variable {n : ℕ}

/-- Weak continuity of the actual compact rotation heat implies joint
measurability as a transition kernel in the time parameter. -/
theorem tensorHeatLaw_measurable (hn : 0 < n) :
    Measurable (fun t : ℝ => tensorHeatLaw n hn (Real.toNNReal t)) := by
  apply Measure.measurable_of_measurable_coe
  let μ := fun t : ℝ => rotationHeatProbability (EuclideanSpace.basisFun (Fin (n+2)) ℝ)
    (n : ℝ) (show 0 < (n : ℝ) by exact_mod_cast hn) (Real.toNNReal t)
  have hμ : Continuous μ := tensorHeatProbability_continuous hn
  have hp (t : ℝ) : IsProbabilityMeasure (tensorHeatLaw n hn (Real.toNNReal t)) := tensorHeatLaw_probability hn _
  intro s hs
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hU =>
      apply LowerSemicontinuous.measurable
      rw [lowerSemicontinuous_iff_le_liminf]
      exact fun t => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ.continuousAt hU
  | compl U hU ih =>
      have he (t : ℝ) : tensorHeatLaw n hn (Real.toNNReal t) Uᶜ =
          1 - tensorHeatLaw n hn (Real.toNNReal t) U := by
        rw [measure_compl hU (measure_ne_top _ _),measure_univ]
      simp only [he]
      exact measurable_const.sub ih
  | iUnion U hU hUm ih =>
      have he (t : ℝ) : tensorHeatLaw n hn (Real.toNNReal t) (⋃ i,U i) =
          ∑' i, tensorHeatLaw n hn (Real.toNNReal t) (U i) := measure_iUnion hU hUm
      simp only [he]
      exact Measurable.tsum ih

def rotationTimeKernel (n : ℕ) (hn : 0 < n) : Kernel ℝ (TensorRotationGroup n) :=
  ⟨fun t => tensorHeatLaw n hn (Real.toNNReal t),tensorHeatLaw_measurable hn⟩

instance rotationTimeKernel_isMarkov (n : ℕ) (hn : 0 < n) :
    IsMarkovKernel (rotationTimeKernel n hn) := ⟨fun t => tensorHeatLaw_probability hn (Real.toNNReal t)⟩

def rotationTimeMixture (hn : 0 < n) (a b : ℝ) : Measure (TensorRotationGroup n) :=
  rotationTimeKernel n hn ∘ₘ (volume.restrict (Ioc a b))

instance rotationTimeMixture_isFinite (hn : 0 < n) (a b : ℝ) :
    IsFiniteMeasure (rotationTimeMixture hn a b) := by
  have := Real.isFiniteMeasure_restrict_Ioc a b
  unfold rotationTimeMixture
  infer_instance

theorem integral_rotationTimeMixture (hn : 0 < n) {a b : ℝ} (hab : a ≤ b)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : TensorRotationGroup n → F} (hf : Continuous f) :
    (∫ g,f g ∂rotationTimeMixture hn a b) =
      ∫ t in a..b, ∫ g,f g ∂tensorHeatLaw n hn (Real.toNNReal t) := by
  let μ := volume.restrict (Ioc a b)
  let κ := rotationTimeKernel n hn
  let : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc a b
  have hi : Integrable f (rotationTimeMixture hn a b) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : rotationTimeMixture hn a b = (κ ∘ₖ Kernel.const Unit μ) () :=
    Measure.comp_eq_comp_const_apply
  rw [hm] at hi ⊢
  rw [Kernel.integral_comp hi,Kernel.const_apply,intervalIntegral.integral_of_le hab]
  rfl

/-- Spatial integration against an interval of actual rotation heat smooths
a jointly smooth rotation probe, including intervals starting at zero. -/
theorem intervalIntegral_rotationHeat_contDiff (hn : 0 < n) {a b : ℝ} (hab : a ≤ b)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Amb n → End n → F} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, ∫ g : TensorRotationGroup n,
      f x (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal t)) := by
  let μ := rotationTimeMixture hn a b
  have hp : Smoothing.CompactParam μ (fun g : TensorRotationGroup n => (g : End n)) := by
    refine ⟨continuous_subtypeVal.aestronglyMeasurable,range (fun g : TensorRotationGroup n => (g : End n)),
      isCompact_range continuous_subtypeVal,ae_of_all _ fun g => mem_range_self g⟩
  have he (x : Amb n) :
      (∫ t in a..b, ∫ g : TensorRotationGroup n, f x (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal t)) =
        ∫ g : TensorRotationGroup n, f x (g : End n) ∂μ := by
    have h : Continuous (fun g : TensorRotationGroup n => f x (g : End n)) :=
      hf.continuous.comp (continuous_const.prodMk continuous_subtypeVal)
    exact (integral_rotationTimeMixture hn hab h).symm
  rw [funext he]
  exact hp.smooth_integral hf

end YauGap.Recovery
