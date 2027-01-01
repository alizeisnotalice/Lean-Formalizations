module

public import Gap.Recovery.RecoveryBracket
public import Gap.Recovery.RecoveryBandFubini

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- The actual round heat observation, integrated against a finite
starting law. -/
def observedPairProfile (μ : Measure (Amb n)) (t : ℝ) (F : Amb n → Amb n → ℝ)
    (r : ℝ) : ℝ := ∫ y,pairHeat n t F r y ∂μ

theorem observedPairProfile_measurable (μ : Measure (Amb n)) [IsFiniteMeasure μ] (t : ℝ)
    {F : Amb n → Amb n → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (observedPairProfile μ t F) :=
  (pairHeat_measurable n t hF).stronglyMeasurable.integral_prod_right'.measurable

theorem observedPairProfile_nonneg_le (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {F : Amb n → Amb n → ℝ} (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hF₀ : ∀ y x, ‖y‖ = Real.sqrt n → ‖x‖ = Real.sqrt n → 0 ≤ F y x)
    (hFB : ∀ y x, ‖y‖ = Real.sqrt n → ‖x‖ = Real.sqrt n → F y x ≤ B)
    {t r : ℝ} (htr : 0 < r*t) :
    0 ≤ observedPairProfile μ t F r ∧ observedPairProfile μ t F r ≤ B*μ.real univ := by
  have hpair : ∀ᵐ y ∂μ, 0 ≤ pairHeat n t F r y ∧ pairHeat n t F r y ≤ B := by
    filter_upwards [hμ] with y hy
    refine ⟨integral_nonneg_of_ae ((round_support n).mono fun x hx => ?_),?_⟩
    · exact mul_nonneg (kernel_positive hn htr hy hx).le (hF₀ y x hy hx)
    · exact (le_abs_self _).trans (pairHeat_abs_le hn htr hy hF (fun x hx => by
        rw [abs_of_nonneg (hF₀ y x hy hx)]
        exact hFB y x hy hx))
  have hI : Integrable (pairHeat n t F r) μ := Integrable.of_bound
    ((pairHeat_measurable n t hF).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
    (hpair.mono fun _ hy => by rw [Real.norm_of_nonneg hy.1]; exact hy.2)
  refine ⟨integral_nonneg_of_ae (hpair.mono fun _ h => h.1),?_⟩
  change (∫ y,pairHeat n t F r y ∂μ) ≤ _
  have hm := integral_mono_ae hI (integrable_const B) (hpair.mono fun _ h => h.2)
  rw [integral_const,smul_eq_mul,mul_comm] at hm
  exact hm

theorem observedPairProfile_fraction (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {F : Amb n → Amb n → ℝ} (hF : Measurable (Function.uncurry F)) {B : ℝ}
    (hF₀ : ∀ y x, ‖y‖ = Real.sqrt n → ‖x‖ = Real.sqrt n → 0 ≤ F y x)
    (hFB : ∀ y x, ‖y‖ = Real.sqrt n → ‖x‖ = Real.sqrt n → F y x ≤ B)
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    (∫⁻ r, ENNReal.ofReal (observedPairProfile μ t F r) ∂recoveryAverageLaw h) =
      ENNReal.ofReal (h⁻¹*(∫ r in h..2*h,observedPairProfile μ t F r)) := by
  let ν := recoveryAverageLaw h
  let _ : IsProbabilityMeasure ν := recoveryAverageLaw_probability hh
  have hν : ∀ᵐ r ∂ν, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  have hP := hν.mono fun r hr =>
    observedPairProfile_nonneg_le hn μ hμ hF hF₀ hFB (mul_pos (hh.trans hr.1) ht)
  have hi : Integrable (observedPairProfile μ t F) ν := Integrable.of_bound
    (observedPairProfile_measurable μ t hF).aestronglyMeasurable (B*μ.real univ)
    (hP.mono fun _ hr => by rw [Real.norm_of_nonneg hr.1]; exact hr.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (hP.mono fun _ hr => hr.1),
    recoveryAverageLaw_real_integral hh]

/-- The joint test used for the gradient tail is measurable and bounded
by one, including when the physical time varies. -/
theorem largeGradientIndicator_uncurry_measurable {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (t η : ℝ) :
    Measurable (fun p : Amb n × Amb n => largeGradientIndicator t η f p.2) :=
  measurable_const.indicator (measurableSet_lt measurable_const
    ((continuous_const.mul (contDiff_gradS hf).continuous.norm).measurable.comp measurable_snd))

theorem largeDisplacementIndicator_uncurry_measurable {f : Amb n → ℝ}
    (hf : Continuous f) (d : ℝ) :
    Measurable (Function.uncurry (largeDisplacementIndicator d f)) :=
  measurable_const.indicator (measurableSet_lt measurable_const
    (((hf.comp continuous_snd).sub (hf.comp continuous_fst)).abs.measurable))

end YauGap.Recovery
