module

public import Gap.Recovery.RecoveryPairFraction

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- The nonnegative amplitude-window error with the physical time factor. -/
def observedRangeError (μ : Measure (Amb n)) (f ρ b : Amb n → ℝ)
    (s c C t r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t*observedPairProfile μ t (fun _ => displacementRangeError f ρ b s c C) r)

theorem observedRangeError_measurable (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    {f ρ b : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hρ : Continuous ρ)
    (hb : Continuous b) (s c C t : ℝ) :
    Measurable (observedRangeError μ f ρ b s c C t) :=
  ((observedPairProfile_measurable μ t (F := fun _ => displacementRangeError f ρ b s c C)
    ((displacementRangeError_measurable hf hρ hb s c C).comp measurable_snd)).const_mul t).ennreal_ofReal

/-- The averaged gradient probability estimate in a form that can
be integrated against the infinite log-time measure without assuming
each summand integrable in advance. -/
theorem observedGradientTail_fraction_bound {c C : ℝ} (hc : 0 < c) (hC : c ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (μ : Measure (Amb n)) [IsFiniteMeasure μ], (∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) →
      ∀ {f ρ b : Amb n → ℝ}, ContDiff ℝ ∞ f → Continuous ρ → Continuous b →
      (∀ᵐ y ∂μ, f y ∈ Icc c C) →
      ∀ {s t h η : ℝ}, 0 < s → 0 < t → 0 < h → 0 < η →
      (∀ x, ‖x‖ = Real.sqrt n → ρ x*b x = -s*lapS f x) →
      ∀ {d : ℝ}, d ∈ Ioo 0 (c/8) →
      (∫⁻ r, ENNReal.ofReal (observedGradientTail μ f t η r) ∂recoveryAverageLaw h) ≤
        (∫⁻ r, ENNReal.ofReal (observedDisplacementTail μ f t d r) ∂recoveryAverageLaw h) +
        ENNReal.ofReal (2*K*d/(h*η^2))*μ univ + ENNReal.ofReal (K*d/η^2)*
          ∫⁻ r, observedRangeError μ f ρ b s c C t r ∂recoveryAverageLaw h := by
  obtain ⟨K,hK,hGrad⟩ := actual_averaged_gradient_probability hc hC
  refine ⟨K,hK,?_⟩
  intro n hn μ hμFin hμ f ρ b hf hρ hb hAmp s t h η hs ht hh hη hCharge d hd
  have hG₀ (y x : Amb n) (_ : ‖y‖ = Real.sqrt n) (_ : ‖x‖ = Real.sqrt n) :
      0 ≤ largeGradientIndicator t η f x := by unfold largeGradientIndicator; split_ifs <;> norm_num
  have hG₁ (y x : Amb n) (_ : ‖y‖ = Real.sqrt n) (_ : ‖x‖ = Real.sqrt n) :
      largeGradientIndicator t η f x ≤ 1 := by unfold largeGradientIndicator; split_ifs <;> norm_num
  have hD₀ (y x : Amb n) (_ : ‖y‖ = Real.sqrt n) (_ : ‖x‖ = Real.sqrt n) :
      0 ≤ largeDisplacementIndicator d f y x := by unfold largeDisplacementIndicator; split_ifs <;> norm_num
  have hD₁ (y x : Amb n) (_ : ‖y‖ = Real.sqrt n) (_ : ‖x‖ = Real.sqrt n) :
      largeDisplacementIndicator d f y x ≤ 1 := by unfold largeDisplacementIndicator; split_ifs <;> norm_num
  have hG := observedPairProfile_fraction hn μ hμ (F := fun _ => largeGradientIndicator t η f) (largeGradientIndicator_uncurry_measurable hf t η)
    hG₀ hG₁ ht hh
  have hD := observedPairProfile_fraction hn μ hμ (largeDisplacementIndicator_uncurry_measurable hf.continuous d)
    hD₀ hD₁ ht hh
  let F := displacementRangeError f ρ b s c C
  let R := observedPairProfile μ t (fun _ => F)
  let P := fun x => ‖gradS f x‖^2+|ρ x*b x|/s
  have hP : Continuous P := ((contDiff_gradS hf).continuous.norm.pow 2).add ((hρ.mul hb).abs.div_const _)
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : Amb n) _).exists_bound_of_continuousOn hP.continuousOn
  have hF := displacementRangeError_measurable hf hρ hb s c C
  have hF₀ := displacementRangeError_nonneg f ρ b hs c C
  have hF₁ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : F x ≤ max B 0 := by
    dsimp only [F,displacementRangeError]
    split_ifs
    · exact ((le_abs_self (P x)).trans (hB x (mem_sphere_zero_iff_norm.mpr hx))).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hE := observedPairProfile_fraction hn μ hμ (F := fun _ => F) (hF.comp measurable_snd)
    (fun y x _ _ => hF₀ x) (fun y x _ hx => hF₁ x hx) ht hh
  have he : (∫⁻ r, observedRangeError μ f ρ b s c C t r ∂recoveryAverageLaw h) =
      ENNReal.ofReal (t*(h⁻¹*(∫ r in h..2*h,R r))) := by
    simp only [observedRangeError,ENNReal.ofReal_mul ht.le]
    rw [lintegral_const_mul _ ((observedPairProfile_measurable μ t (F := fun _ => F) (hF.comp measurable_snd)).ennreal_ofReal),
      hE,← ENNReal.ofReal_mul ht.le]
  have hν : ∀ᵐ r ∂recoveryAverageLaw h, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  have hNonneg {G : ℝ → ℝ} (hG : ∀ r ∈ Ioc h (2*h), 0 ≤ G r) :
      0 ≤ h⁻¹*(∫ r in h..2*h,G r) := by
    rw [← recoveryAverageLaw_real_integral hh]
    exact integral_nonneg_of_ae (hν.mono fun _ hr => hG _ hr)
  have hDisp₀ : 0 ≤ h⁻¹*(∫ r in h..2*h,observedDisplacementTail μ f t d r) :=
    hNonneg (fun r hr => (observedDisplacementTail_nonneg_le_mass hn μ hμ hf.continuous ht (hh.trans hr.1) d).1)
  have hError₀ : 0 ≤ h⁻¹*(∫ r in h..2*h,R r) := hNonneg fun r hr =>
    (observedPairProfile_nonneg_le hn μ hμ (F := fun _ => F) (hF.comp measurable_snd)
      (fun y x _ _ => hF₀ x) (fun y x _ hx => hF₁ x hx) (mul_pos (hh.trans hr.1) ht)).1
  have hd₀ : 0 < d := hd.1
  have h₁ : 0 ≤ 2*K*d/(h*η^2) := by positivity
  have h₂ : 0 ≤ K*d/η^2 := by positivity
  change (∫⁻ r, ENNReal.ofReal (observedGradientTail μ f t η r) ∂recoveryAverageLaw h) =
    ENNReal.ofReal (h⁻¹*(∫ r in h..2*h,observedGradientTail μ f t η r)) at hG
  change (∫⁻ r, ENNReal.ofReal (observedDisplacementTail μ f t d r) ∂recoveryAverageLaw h) =
    ENNReal.ofReal (h⁻¹*(∫ r in h..2*h,observedDisplacementTail μ f t d r)) at hD
  rw [hG,hD,he,← ENNReal.ofReal_toReal (measure_ne_top μ univ),← ENNReal.ofReal_mul h₁,
    ← ENNReal.ofReal_mul h₂,← ENNReal.ofReal_add hDisp₀ (mul_nonneg h₁ ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_add (add_nonneg hDisp₀ (mul_nonneg h₁ ENNReal.toReal_nonneg))
      (mul_nonneg h₂ (mul_nonneg ht.le hError₀))]
  apply ENNReal.ofReal_le_ofReal
  have hg := hGrad n hn μ hμ hf hρ hb hAmp s t h η hs ht hh hη hCharge d hd.1 hd.2
  change (∫ r in h..2*h, observedGradientTail μ f t η r) ≤
    (∫ r in h..2*h, observedDisplacementTail μ f t d r) +
      (2*K*d*(μ univ).toReal+(K*d*t)*(∫ r in h..2*h,R r))/η^2 at hg
  refine (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hh.le)).trans_eq ?_
  ring

end YauGap.Recovery
