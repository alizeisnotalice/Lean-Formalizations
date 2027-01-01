module

public import Gap.Recovery.DisplacementAverage

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving
open scoped ContDiff Topology

variable {n : ℕ}

/-- Indicator of a large gradient in the true two-point heat law. -/
def largeGradientIndicator (t η : ℝ) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  if η < Real.sqrt t*‖gradS f x‖ then 1 else 0

/-- Indicator of scalar displacement above the fixed tolerance. -/
def largeDisplacementIndicator (d : ℝ) (f : Amb n → ℝ) (y x : Amb n) : ℝ :=
  if d < |f x-f y| then 1 else 0

private theorem grad_indicator_le_displacement_add_near
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (d : ℝ) (f : Amb n → ℝ) (x y : Amb n) :
    largeGradientIndicator t η f x ≤ largeDisplacementIndicator d f y x +
        (t/η^2)*nearDisplacementGradient f d (f y) x := by
  have hn : 0 ≤ nearDisplacementGradient f d (f y) x := by
    unfold nearDisplacementGradient
    split_ifs <;> positivity
  by_cases hFar : d < |f x-f y|
  · unfold largeGradientIndicator largeDisplacementIndicator
    rw [ite_eq_left hFar]
    split_ifs <;> linarith only [mul_nonneg (div_nonneg ht.le (sq_nonneg η)) hn]
  by_cases hLarge : η < Real.sqrt t*‖gradS f x‖
  · simp only [largeGradientIndicator,largeDisplacementIndicator,nearDisplacementGradient,
      ite_eq_left hLarge,ite_eq_right hFar,ite_eq_left (le_of_not_gt hFar),zero_add]
    have hPow := pow_le_pow_left₀ hη.le hLarge.le 2
    rw [mul_pow,Real.sq_sqrt ht.le] at hPow
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos hη)).2 (by simpa only [one_mul] using hPow)
  · simp only [largeGradientIndicator,largeDisplacementIndicator,ite_eq_right hLarge,ite_eq_right hFar,zero_add]
    positivity

/-- The finite averaged Markov decomposition in (M:30), measured with the
literal two-point heat law and fixed scalar tolerance. -/
theorem actual_observed_gradient_split (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {t h η : ℝ}
    (ht : 0 < t) (hh : 0 < h) (hη : 0 < η) (d : ℝ) :
    (∫ r in h..2*h, ∫ y, pairHeat n t (fun _ => largeGradientIndicator t η f) r y ∂μ) ≤
      (∫ r in h..2*h, ∫ y, pairHeat n t (largeDisplacementIndicator d f) r y ∂μ) + (t/η^2)*
        (∫ r in h..2*h, ∫ y, pairHeat n t (fun y => nearDisplacementGradient f d (f y)) r y ∂μ) := by
  let F := fun _ : Amb n => largeGradientIndicator t η f
  let G := largeDisplacementIndicator d f
  let H := fun y => nearDisplacementGradient f d (f y)
  let α := t/η^2
  let ν := volume.restrict (Ioc h (2*h))
  have hFm : Measurable (Function.uncurry F) := by
    let B := {x : Amb n | η < Real.sqrt t*‖gradS f x‖}
    have hB : MeasurableSet B := measurableSet_lt measurable_const
      (continuous_const.mul (contDiff_gradS hf).continuous.norm).measurable
    change Measurable (fun p : Amb n × Amb n => largeGradientIndicator t η f p.2)
    exact ((measurable_const (a := (1 : ℝ))).indicator hB).comp measurable_snd
  have hGm : Measurable (Function.uncurry G) := by
    let B := {p : Amb n × Amb n | d < |f p.2-f p.1|}
    have hB : MeasurableSet B := measurableSet_lt measurable_const
      (((hf.continuous.comp continuous_snd).sub (hf.continuous.comp continuous_fst)).abs.measurable)
    exact (measurable_const (a := (1 : ℝ))).indicator hB
  have hHm : Measurable (Function.uncurry H) := nearDisplacement_pair_measurable hf d
  have hFbd (y x : Amb n) : |F y x| ≤ 1 := by
    unfold F largeGradientIndicator
    split_ifs <;> norm_num
  have hGbd (y x : Amb n) : |G y x| ≤ 1 := by
    unfold G largeDisplacementIndicator
    split_ifs <;> norm_num
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (((contDiff_gradS hf).continuous.norm.pow 2).continuousOn)
  have hHbd (y x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |H y x| ≤ B := by
    have hB₁ := hB x (mem_sphere_zero_iff_norm.mpr hx)
    change |‖gradS f x‖^2| ≤ B at hB₁
    unfold H nearDisplacementGradient
    split_ifs
    · exact hB₁
    · rw [abs_zero]
      exact (abs_nonneg _).trans hB₁
  have hFI := pairHeat_integrable hn hμ ht hh hFm (fun y x _ _ => hFbd y x)
  have hGI := pairHeat_integrable hn hμ ht hh hGm (fun y x _ _ => hGbd y x)
  have hHI := pairHeat_integrable hn hμ ht hh hHm (fun y x _ hx => hHbd y x hx)
  have hPt : ∀ᵐ p : ℝ × Amb n ∂ν.prod μ,
      pairHeat n t F p.1 p.2 ≤ pairHeat n t G p.1 p.2 + α*pairHeat n t H p.1 p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p => pairHeat n t F p.1 p.2 ≤
      pairHeat n t G p.1 p.2 + α*pairHeat n t H p.1 p.2) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      filter_upwards [hμ] with y hy
      have hp := mul_pos (hh.trans hr.1) ht
      have hSL (V : Amb n → Amb n → ℝ) (hV : Measurable (Function.uncurry V))
          {b : ℝ} (hVb : ∀ x, ‖x‖ = Real.sqrt n → |V y x| ≤ b) :
          Integrable (fun x => kernel n (r*t) y x*V y x) (round n) :=
        integrable_heatKernel_times ((bounded_round_measurable_toLp
          (hV.comp (measurable_const.prodMk measurable_id)) hVb).integrable (by norm_num)) hn hp y
      have hR := integral_mono_ae (hSL F hFm (fun x _ => hFbd y x))
        ((hSL G hGm (fun x _ => hGbd y x)).add ((hSL H hHm (hHbd y)).const_mul α))
        ((round_support n).mono fun x hx => by
          have hp₀ := (kernel_positive hn hp hy hx).le
          have h := mul_le_mul_of_nonneg_left (grad_indicator_le_displacement_add_near ht hη d f x y) hp₀
          change kernel n (r*t) y x*F y x ≤
            kernel n (r*t) y x*G y x+α*(kernel n (r*t) y x*H y x)
          linarith only [h])
      change _ ≤ ∫ x, kernel n (r*t) y x*G y x + α*(kernel n (r*t) y x*H y x) ∂round n at hR
      rw [integral_add (hSL G hGm (fun x _ => hGbd y x)) ((hSL H hHm (hHbd y)).const_mul α),
        integral_const_mul] at hR
      exact hR
    · exact (measurableSet_le (pairHeat_measurable n t hFm)
        ((pairHeat_measurable n t hGm).add ((pairHeat_measurable n t hHm).const_mul α)))
  rw [intervalIntegral.integral_of_le (by linarith only [hh] : h ≤ 2*h),
    intervalIntegral.integral_of_le (by linarith only [hh] : h ≤ 2*h),
    intervalIntegral.integral_of_le (by linarith only [hh] : h ≤ 2*h)]
  change (∫ r, ∫ y, pairHeat n t F r y ∂μ ∂ν) ≤
    (∫ r, ∫ y, pairHeat n t G r y ∂μ ∂ν) + α*(∫ r, ∫ y, pairHeat n t H r y ∂μ ∂ν)
  have hM := integral_mono_ae hFI (hGI.add (hHI.const_mul α)) hPt
  change _ ≤ ∫ p, pairHeat n t G p.1 p.2 + α*pairHeat n t H p.1 p.2 ∂ν.prod μ at hM
  rw [integral_add hGI (hHI.const_mul α),integral_const_mul] at hM
  rwa [integral_prod _ hFI,integral_prod _ hGI,integral_prod _ hHI] at hM

end YauGap.Recovery
