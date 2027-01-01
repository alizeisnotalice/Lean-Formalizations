module

public import Gap.Recovery.RecoveryAverageLaw

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat
open scoped ContDiff Topology ENNReal

/-- The fractional-time gradient tail under the genuine heat pair law. -/
def observedGradientTail {n : ℕ} (μ : Measure (Amb n))
    (f : Amb n → ℝ) (t η r : ℝ) : ℝ :=
  ∫ y, pairHeat n t (fun _ => largeGradientIndicator t η f) r y ∂μ

/-- The fractional-time scalar displacement tail under the same law. -/
def observedDisplacementTail {n : ℕ} (μ : Measure (Amb n))
    (f : Amb n → ℝ) (t d r : ℝ) : ℝ :=
  ∫ y, pairHeat n t (largeDisplacementIndicator d f) r y ∂μ

theorem observedDisplacementTail_measurable {n : ℕ} (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    {f : Amb n → ℝ} (hf : Continuous f) (t d : ℝ) :
    Measurable (observedDisplacementTail μ f t d) := by
  let B := {p : Amb n × Amb n | d < |f p.2-f p.1|}
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (((hf.comp continuous_snd).sub (hf.comp continuous_fst)).abs.measurable)
  have hf' : Measurable (Function.uncurry (largeDisplacementIndicator d f)) :=
    (measurable_const (a := (1 : ℝ))).indicator hB
  exact (pairHeat_measurable n t hf').stronglyMeasurable.integral_prod_right'.measurable

theorem observedDisplacementTail_nonneg_le_mass {n : ℕ} (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {f : Amb n → ℝ} (hf : Continuous f) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (d : ℝ) :
    0 ≤ observedDisplacementTail μ f t d r ∧ observedDisplacementTail μ f t d r ≤ μ.real univ := by
  let G := largeDisplacementIndicator d f
  let B := {p : Amb n × Amb n | d < |f p.2-f p.1|}
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (((hf.comp continuous_snd).sub (hf.comp continuous_fst)).abs.measurable)
  have hG : Measurable (Function.uncurry G) := (measurable_const (a := (1 : ℝ))).indicator hB
  have hpt : ∀ᵐ y ∂μ, 0 ≤ pairHeat n t G r y ∧ pairHeat n t G r y ≤ 1 := by
    filter_upwards [hμ] with y hy
    refine ⟨integral_nonneg_of_ae ((round_support n).mono fun x hx => ?_),?_⟩
    · change 0 ≤ kernel n (r*t) y x*G y x
      have hk := (kernel_positive hn (mul_pos hr ht) hy hx).le
      unfold G largeDisplacementIndicator
      split_ifs <;> positivity
    · exact (le_abs_self _).trans (pairHeat_abs_le hn (mul_pos hr ht) hy hG (fun x _ => by
        unfold G largeDisplacementIndicator
        split_ifs <;> norm_num))
  have hI : Integrable (pairHeat n t G r) μ :=
    Integrable.of_bound ((pairHeat_measurable n t hG).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (hpt.mono fun y hy => by rw [Real.norm_of_nonneg hy.1]; exact hy.2)
  refine ⟨integral_nonneg_of_ae (hpt.mono fun _ hx => hx.1),?_⟩
  have h := integral_mono_ae hI (integrable_const (1:ℝ)) (hpt.mono fun _ hx => hx.2)
  rwa [integral_const,smul_eq_mul,mul_one] at h

/-- The actual averaged small-gradient conclusion for a sequence of local
charges, allowing the sphere dimension and scale to vary with the input.
The fixed-interval bound on the amplitude-restricted error is the one
supplied by the moving bands in (M:24) and (M:6). -/
theorem limsup_observed_gradient_of_fixed_displacement
    {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (n : ℕ → ℕ) (hn : ∀ i, 0 < n i)
    (μ : (i : ℕ) → Measure (Amb (n i))) (hFinite : ∀ i, IsFiniteMeasure (μ i))
    (hμ : ∀ i, ∀ᵐ y ∂μ i, ‖y‖ = Real.sqrt (n i))
    (f ρ b : (i : ℕ) → Amb (n i) → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hρ : ∀ i, Continuous (ρ i)) (hb : ∀ i, Continuous (b i))
    (hAmp : ∀ i, ∀ᵐ y ∂μ i, f i y ∈ Icc c C)
    (s t : ℕ → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hCharge : ∀ i x, ‖x‖ = Real.sqrt (n i) → ρ i x*b i x = -(s i)*lapS (f i) x)
    {h η M B E : ℝ} (hh : 0 < h) (hη : 0 < η) (hM : 0 ≤ M) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hMass : ∀ i, (μ i).real univ ≤ M)
    (hError : ∀ i, t i*(∫ r in h..2*h, ∫ y, pairHeat (n i) (t i)
      (fun _ => displacementRangeError (f i) (ρ i) (b i) (s i) c C) r y ∂μ i) ≤ E)
    (hDisp : ∀ d ∈ Ioo 0 (c/8), ∀ r ∈ Ioc h (2*h),
      limsup (fun i => observedDisplacementTail (μ i) (f i) (t i) d r) atTop ≤ B) :
    limsup (fun i => ENNReal.ofReal (h⁻¹*(∫ r in h..2*h, observedGradientTail (μ i) (f i) (t i) η r))) atTop ≤
      ENNReal.ofReal B := by
  obtain ⟨K,hK,hGrad⟩ := actual_averaged_gradient_probability hc hC
  let D := h⁻¹*K*(2*M+E)/η^2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine limsup_recovery_average_of_fixed_tolerance hh
    (fun i => h⁻¹*(∫ r in h..2*h, observedGradientTail (μ i) (f i) (t i) η r))
    (fun d i r => observedDisplacementTail (μ i) (f i) (t i) d r)
    hB hM hD (show 0 < c/8 by positivity) ?_ ?_ hDisp ?_
  · intro d hd i
    let _ := hFinite i
    exact observedDisplacementTail_measurable (μ i) (hf i).continuous (t i) d
  · intro d hd i r hr
    let _ := hFinite i
    have H := observedDisplacementTail_nonneg_le_mass (hn i) (μ i) (hμ i) (hf i).continuous
      (ht i) (hh.trans hr.1) d
    exact ⟨H.1,H.2.trans (hMass i)⟩
  · intro d hd i
    let _ := hFinite i
    have H := hGrad (n i) (hn i) (μ i) (hμ i) (hf i) (hρ i) (hb i) (hAmp i)
      (s i) (t i) h η (hs i) (ht i) hh hη (hCharge i) d hd.1 hd.2
    let R := ∫ r in h..2*h, ∫ y, pairHeat (n i) (t i)
      (fun _ => displacementRangeError (f i) (ρ i) (b i) (s i) c C) r y ∂μ i
    have hM₁ := mul_le_mul_of_nonneg_left (hMass i) (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK) hd.1.le)
    have hE₁ := mul_le_mul_of_nonneg_left (hError i) (mul_nonneg hK hd.1.le)
    have hS : 2*K*d*(μ i univ).toReal+(K*d*t i)*R ≤ K*d*(2*M+E) := by
      change (K*d)*(t i*R) ≤ _ at hE₁
      unfold Measure.real at hM₁
      linarith only [hM₁,hE₁]
    have hDiv := div_le_div_of_nonneg_right hS (sq_nonneg η)
    change (∫ r in h..2*h, observedGradientTail (μ i) (f i) (t i) η r) ≤
      (∫ r in h..2*h, observedDisplacementTail (μ i) (f i) (t i) d r) +
        (2*K*d*(μ i univ).toReal+(K*d*t i)*R)/η^2 at H
    refine (mul_le_mul_of_nonneg_left (H.trans (add_le_add_right hDiv _)) (inv_nonneg.mpr hh.le)).trans_eq ?_
    change _ = _ + D*d
    dsimp only [D]
    ring

end YauGap.Recovery
