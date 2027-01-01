module

public import Gap.Angular.ZonalHeatMatching
public import Gap.Angular.ZonalMeasureUniqueness

open MeasureTheory Set
open scoped ContDiff

@[expose] public section

namespace YauGap.Heat

open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {x : Amb n} {t : ℝ}

noncomputable def kernelMeasure (n : ℕ) (t : ℝ) (x : Amb n) : Measure (Amb n) :=
  (round n).withDensity (fun y ↦ ENNReal.ofReal (kernel n t x y))

theorem kernelMeasure_probability (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n) :
    IsProbabilityMeasure (kernelMeasure n t x) := by
  constructor
  have hi : Integrable (kernel n t x) (round n) :=
    (isotropic_round_stress hn).integrable (kernel_slice hn ht x).continuous
  rw [kernelMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      ((round_support n).mono (fun _ hy ↦ (kernel_positive hn ht hx hy).le)),
    kernel_mass hn ht hx,ENNReal.ofReal_one]

theorem integral_kernelMeasure (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Amb n → E) :
    (∫ y, f y ∂kernelMeasure n t x) = ∫ y, kernel n t x y • f y ∂round n := by
  rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul
      ((kernel_slice hn ht x).continuous.measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)) f]
  exact integral_congr_ae ((round_support n).mono (fun _ hy ↦ by
    simp only [ENNReal.toReal_ofReal (kernel_positive hn ht hx hy).le]))

/-- The pushforward of the compact rotational heat probability under the
orbit map is exactly the scalar heat kernel of the scaled sphere. -/
theorem roundRotationHeat_pushforward (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n) :
    ((roundRotationHeatLaw n hn).law t).map (fun g ↦ (roundRotationHeatLaw n hn).rotation g x) =
      kernelMeasure n t x := by
  let L := roundRotationHeatLaw n hn
  let T := fun g ↦ L.rotation g x
  let μ := (L.law t).map T
  let ν := kernelMeasure n t x
  have hT : Measurable T := L.measurable_rotate x
  have hL : IsProbabilityMeasure (L.law t) := L.probability t ht
  have hμprob : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr hL
  have hνprob : IsProbabilityMeasure ν := kernelMeasure_probability hn ht hx
  have hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n := by
    have hs : MeasurableSet {y : Amb n | ‖y‖ = Real.sqrt n} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    rw [ae_map_iff hT.aemeasurable hs]
    exact Filter.Eventually.of_forall (fun g ↦ (L.rotation g).norm_map x |>.trans hx)
  have hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n := (withDensity_absolutelyContinuous _ _).ae_le (round_support n)
  refine measure_eq_of_zonePower_moments hn μ ν hμ hν ?_
  intro y hy j
  have hF : Continuous (power n j ∘ coord y) :=
    (power_smooth n j).continuous.comp (coord_smooth y).continuous
  change (∫ z, (power n j ∘ coord y) z ∂μ) = ∫ z, (power n j ∘ coord y) z ∂ν
  rw [integral_map hT.aemeasurable hF.aestronglyMeasurable, integral_kernelMeasure hn ht hx]
  have he := rotationPower_eq_heatPower hn hy hx j ht.le
  rw [heatPower, heatApply, ite_eq_right ht.ne'] at he
  exact he

theorem roundRotationHeat_integral_scalar (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Amb n → E}
    (hf : AEStronglyMeasurable f (kernelMeasure n t x)) :
    (∫ g, f ((roundRotationHeatLaw n hn).rotation g x) ∂(roundRotationHeatLaw n hn).law t) =
      ∫ y, kernel n t x y • f y ∂round n := by
  let L := roundRotationHeatLaw n hn
  have he := roundRotationHeat_pushforward hn ht hx
  have hf' : AEStronglyMeasurable f ((L.law t).map (fun g ↦ L.rotation g x)) := he.symm ▸ hf
  rw [← integral_map (L.measurable_rotate x).aemeasurable hf', he, integral_kernelMeasure hn ht hx]

end YauGap.Heat
