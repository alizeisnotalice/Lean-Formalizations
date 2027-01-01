module

public import Gap.Recovery.HeatObservationComposition
public import Gap.Recovery.GradientSequence

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The observed marginal equals the literal heat-pair integral for every
measurable test bounded on the physical sphere. In particular, this
identifies the probability events used in the recovery proof. -/
theorem heatObservationLaw_integral_bounded (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {t : ℝ} (ht : 0 < t) {F : Amb n → ℝ} (hF : Measurable F)
    {B : ℝ} (hB : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → |F x| ≤ B) :
    (∫ x, F x ∂heatObservationLaw μ t) = ∫ y, ∫ x, kernel n t y x*F x ∂round n ∂μ := by
  let D := fun x => ∫ y, kernel n t y x ∂μ
  have hD : Measurable D := ((kernel_smooth hn ht).continuous.measurable.stronglyMeasurable.integral_prod_left').measurable
  have hD₀ : ∀ᵐ x ∂round n, 0 ≤ D x := (round_support n).mono fun x hx =>
    integral_nonneg_of_ae (hμ.mono fun y hy => (kernel_positive hn ht hy hx).le)
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  let H := fun p : Amb n × Amb n => kernel n t p.1 p.2*F p.2
  have hH : Measurable H := (kernel_smooth hn ht).continuous.measurable.mul (hF.comp measurable_snd)
  have hSupp : ∀ᵐ p ∂μ.prod (round n), p ∈ S×ˢS :=
    (Measure.ae_prod_mem_iff_ae_ae_mem ((isCompact_sphere _ _).measurableSet.prod
      (isCompact_sphere _ _).measurableSet)).2
        (hμ.mono fun y hy => (round_support n).mono fun x hx =>
          ⟨mem_sphere_zero_iff_norm.mpr hy,mem_sphere_zero_iff_norm.mpr hx⟩)
  obtain ⟨C,hC⟩ := ((isCompact_sphere (0:Amb n) _).prod (isCompact_sphere (0:Amb n) _)).exists_bound_of_continuousOn
    (kernel_smooth hn ht).continuous.continuousOn
  have hI : Integrable H (μ.prod (round n)) := Integrable.of_bound hH.aestronglyMeasurable (C*max B 0)
    (hSupp.mono fun p hp => by
      change |kernel n t p.1 p.2*F p.2| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hC p hp) ((hB _ (mem_sphere_zero_iff_norm.mp hp.2)).trans (le_max_left _ _))
        (abs_nonneg _) ((abs_nonneg _).trans (hC p hp)))
  rw [heatObservationLaw]
  change (∫ x, F x ∂(round n).withDensity (fun x => ENNReal.ofReal (D x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x, ∫ y, H (y,x) ∂μ ∂round n := by
      apply integral_congr_ae
      exact hD₀.mono fun x hx => by
        change (ENNReal.ofReal (D x)).toReal • F x = ∫ y, kernel n t y x*F x ∂μ
        rw [ENNReal.toReal_ofReal hx,smul_eq_mul,integral_mul_const]
    _ = _ := (integral_integral_swap hI).symm

/-- The gradient exception in the averaged recovery argument is the real
mass of the same heated marginal used for the short-time local potential. -/
theorem observedGradientTail_eq_mass (hn : 0 < n) (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {t r η : ℝ} (ht : 0 < t) (hr : 0 < r) :
    observedGradientTail μ f t η r =
      (heatObservationLaw μ (r*t)).real {x | η < Real.sqrt t*‖gradS f x‖} := by
  let B := {x : Amb n | η < Real.sqrt t*‖gradS f x‖}
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_const.mul (contDiff_gradS hf).continuous.norm).measurable
  have hF : Measurable (largeGradientIndicator t η f) := (measurable_const (a := (1:ℝ))).indicator hB
  have hFbd (x : Amb n) : |largeGradientIndicator t η f x| ≤ 1 := by
    unfold largeGradientIndicator
    split_ifs <;> norm_num
  have h := heatObservationLaw_integral_bounded hn μ hμ (mul_pos hr ht) hF (fun x _ => hFbd x)
  change _ = observedGradientTail μ f t η r at h
  rw [← h]
  change (∫ x, B.indicator (fun _ => (1:ℝ)) x ∂heatObservationLaw μ (r*t)) = _
  rw [integral_indicator_const _ hB,smul_eq_mul,mul_one]

end YauGap.Recovery
