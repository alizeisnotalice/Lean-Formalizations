module

public import Gap.Endpoint.ProjectionDual
public import Gap.Endpoint.CoefficientApproximation
public import Gap.Endpoint.SelectedResponseBudgets

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Geometry
open scoped ContDiff ENNReal InnerProductSpace Topology

/-- Tonelli with the actual logarithmic time law, for a volume source
independent of the time and amplitude index. -/
theorem logTime_overlap_lintegral {Ω ι : Type*} [MeasurableSpace Ω]
    (indices : Finset ι) (T : ℝ) (vol : Measure Ω) [SFinite vol]
    (weight : ι → ℝ → Ω → ℝ≥0∞) (F : Ω → ℝ≥0∞) (hF : Measurable F)
    {C : ℝ≥0∞}
    (hw : ∀ i ∈ indices, Measurable (Function.uncurry (weight i)))
    (hC : ∀ x, ∑ i ∈ indices, ∫⁻ t, weight i t x ∂logTime T ≤ C) :
    (∑ i ∈ indices, ∫⁻ t, ∫⁻ x, weight i t x * F x ∂vol ∂logTime T) ≤ C * ∫⁻ x, F x ∂vol := by
  have hw' (i : ι) (hi : i ∈ indices) (t : ℝ) :
      Measurable (weight i t) := (hw i hi).comp (measurable_const.prodMk measurable_id)
  have hI (i : ι) (hi : i ∈ indices) :
      (∫⁻ t, ∫⁻ x, weight i t x * F x ∂vol ∂logTime T) =
        ∫⁻ t, ∫⁻ x, weight i t x * (1 : ℝ≥0∞) ∂vol.withDensity F ∂logTime T := by
    apply lintegral_congr
    intro t
    simp only [mul_one]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hF.aemeasurable
      (hw' i hi t).aemeasurable]
    apply lintegral_congr
    exact fun _ => mul_comm _ _
  have H := weighted_coefficient_error_of_bad_set (vol.withDensity F) indices T weight
    (fun _ _ _ => 1) (bad := univ) MeasurableSet.univ (overlap := C) (large := 1) (small := 1)
    hw (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl) hC
  rw [compl_univ, measure_empty, mul_zero, one_mul, add_zero, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at H
  exact (Finset.sum_congr rfl hI).le.trans H

/-- The first projection bound of (P:25), summed in the actual weighted
logarithmic-time bracket. The dyadic amplitude weights cancel exactly,
so the estimate only uses the unweighted geometric overlap. -/
theorem actual_first_projection_dual_sum {n : ℕ} {ι : Type*} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {y a : Amb n → ℝ} (hy : ContDiff ℝ ∞ y) (ha : ContDiff ℝ ∞ a)
    {s T B Cdm C : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) (hB : 0 ≤ B) (hCdm : 0 ≤ Cdm) (hC : 0 ≤ C)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x * a x = -s * lapS y x)
    (indices : Finset ι) (M : ι → ℝ) (hM : ∀ i ∈ indices, 0 < M i)
    (m : ι → ℝ → Amb n → ℝ) (hm : ∀ i ∈ indices, ∀ t > 0, ContDiff ℝ ∞ (m i t))
    (hBound : ∀ i ∈ indices, ∀ t > 0, ∀ x, ‖x‖ = Real.sqrt n → |m i t x| ≤ B)
    (hMultiplier : ∀ i ∈ indices, ∀ t > 0, ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0) →
      (∫ x, ‖gradS (m i t) x‖ ^ 2 * ‖Y x‖ ^ 2 ∂round n) ≤ Cdm * roundFieldCost n t Y)
    (hS : ∀ i ∈ indices, MeasurableSet {p : ℝ × Amb n | p.2 ∈ tsupport (m i p.1)})
    (hOver : ∀ x, ∑ i ∈ indices, ∫⁻ t,
      ((tsupport (m i t)).indicator (fun _ => (1 : ℝ≥0∞)) x) ∂logTime T ≤ ENNReal.ofReal C) :
    let X i t := fun x => (ρ x * m i t x) • A x (gradS ((M i)⁻¹ • a) x)
    let Z := fun x => hsSq (correctedTensor ρ A s y a x)
    let V := fun x => ‖gradS y x‖ ^ 2
    (∑ i ∈ indices, ENNReal.ofReal (M i)^2 * ∫⁻ t,
      ENNReal.ofReal (roundTangentDualNorm n t (X i t) ^ 2) ∂logTime T) ≤
      ENNReal.ofReal (4 * (Cdm+B^2) * C) * (∫⁻ x, ENNReal.ofReal (Z x) ∂round n) +
      ENNReal.ofReal (2 * s^2 * B^2 * T * C) * (∫⁻ x, ENNReal.ofReal (V x) ∂round n) := by
  let X i t := fun x => (ρ x * m i t x) • A x (gradS ((M i)⁻¹ • a) x)
  let Z := fun x => hsSq (correctedTensor ρ A s y a x)
  let V := fun x => ‖gradS y x‖ ^ 2
  let weight i t x := (tsupport (m i t)).indicator (fun _ => (1 : ℝ≥0∞)) x
  let c₁ := 4 * (Cdm+B^2)
  let c₂ := 2 * s^2 * B^2 * T
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hZc : Continuous Z :=
    ((LinearMap.continuous_of_finiteDimensional _).comp
      ((Geometry.contDiff_covD (Geometry.contDiff_gradS hy)).const_smul s |>.add
        ((h.1.mul ha).smul (Geometry.contDiff_proj.sub h.2.1))).continuous).norm.pow 2
  have hVc : Continuous V := (Geometry.contDiff_gradS hy).continuous.norm.pow 2
  have hZ : Measurable (fun x => ENNReal.ofReal (Z x)) := hZc.measurable.ennreal_ofReal
  have hV : Measurable (fun x => ENNReal.ofReal (V x)) := hVc.measurable.ennreal_ofReal
  have hw (i : ι) (hi : i ∈ indices) : Measurable (Function.uncurry (weight i)) := by
    have hEq : Function.uncurry (weight i) =
        {p : ℝ × Amb n | p.2 ∈ tsupport (m i p.1)}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext p
      by_cases hp : p.2 ∈ tsupport (m i p.1) <;> simp [weight, Function.uncurry, hp]
    rw [hEq]
    exact measurable_const.indicator (hS i hi)
  let F := fun x => c₁ * Z x + c₂ * V x
  have hF : Continuous F := (hZc.const_mul c₁).add (hVc.const_mul c₂)
  have hF₀ (x : Amb n) : 0 ≤ F x := by
    unfold F V Z hsSq
    positivity
  have htAE : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hpoint (i : ι) (hi : i ∈ indices) :
      ENNReal.ofReal (M i)^2 * (∫⁻ t, ENNReal.ofReal (roundTangentDualNorm n t (X i t) ^ 2)
        ∂logTime T) ≤ ∫⁻ t, ∫⁻ x, weight i t x * ENNReal.ofReal (F x) ∂round n ∂logTime T := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by simp))]
    apply lintegral_mono_ae
    filter_upwards [htAE] with t ht
    let S := tsupport (m i t)
    have hSmeas : MeasurableSet S := (isClosed_tsupport _).measurableSet
    have hP := actual_first_projection_dual_bound hn h hy ha (hm i hi t ht.1)
      hs ht.1 (hM i hi) hB hCdm hCharge (hBound i hi t ht.1) (hMultiplier i hi t ht.1)
    change (roundTangentDualNorm n t (X i t)) ^ 2 ≤
      ((M i)⁻¹)^2 * (c₁ * (∫ x in S, Z x ∂round n) +
        2 * s^2 * B^2 * t * (∫ x in S, V x ∂round n)) at hP
    have hm := mul_le_mul_of_nonneg_left hP (sq_nonneg (M i))
    have hcancel : (M i)^2 * ((M i)⁻¹)^2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (hM i hi).ne', one_pow]
    rw [← mul_assoc, hcancel, one_mul] at hm
    have hb : 2 * s^2 * B^2 * t * (∫ x in S, V x ∂round n) ≤ c₂ * (∫ x in S, V x ∂round n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity))
        (integral_nonneg fun _ => sq_nonneg _)
    have hFint (G : Amb n → ℝ) (hG : Continuous G) : Integrable G ((round n).restrict S) :=
      ((isotropic_round_stress hn).integrable hG).integrableOn
    have hI : (M i)^2 * (roundTangentDualNorm n t (X i t)) ^ 2 ≤ (∫ x in S, F x ∂round n) := by
      unfold F
      rw [integral_add ((hFint Z hZc).const_mul c₁) ((hFint V hVc).const_mul c₂), integral_const_mul,
        integral_const_mul]
      exact hm.trans (add_le_add le_rfl hb)
    have hExp := ENNReal.ofReal_le_ofReal hI
    rw [ENNReal.ofReal_mul (sq_nonneg (M i)), ENNReal.ofReal_pow (hM i hi).le,
      ofReal_integral_eq_lintegral_ofReal (hFint F hF) (Eventually.of_forall hF₀),
      ← lintegral_indicator hSmeas] at hExp
    refine hExp.trans_eq ?_
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · simp [weight, S, hx]
    · simp [weight, S, hx]
  have hbracket := logTime_overlap_lintegral indices T (round n) weight (fun x => ENNReal.ofReal (F x))
    hF.measurable.ennreal_ofReal hw hOver
  have hFexp (x : Amb n) :
      ENNReal.ofReal (F x) = ENNReal.ofReal c₁ * ENNReal.ofReal (Z x) +
        ENNReal.ofReal c₂ * ENNReal.ofReal (V x) := by
    unfold F
    have hZ₀ : 0 ≤ Z x := sq_nonneg _
    have hV₀ : 0 ≤ V x := sq_nonneg _
    rw [ENNReal.ofReal_add (mul_nonneg hc₁ hZ₀) (mul_nonneg hc₂ hV₀),
      ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂]
  have hsum := (Finset.sum_le_sum hpoint).trans hbracket
  simp_rw [hFexp] at hsum
  have hFirst : Measurable (fun x => ENNReal.ofReal c₁ * ENNReal.ofReal (Z x)) :=
    measurable_const.mul hZ
  rw [lintegral_add_left hFirst, lintegral_const_mul _ hZ,
    lintegral_const_mul _ hV, mul_add, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hC] at hsum
  simpa only [c₁, c₂, mul_comm C] using hsum

/-- The normalized vanishing conclusion of the first part of (P:25),
with the bound supplied by the actual logarithmic bracket estimate.
The tested dimensions and probability laws may vary in the selected
sequence. -/
theorem selected_first_projection_dual_tendsto (I : ℕ → Input) {C : ℝ}
    (r : Selection.CommonTestResponses I C) (cost : ℕ → ℝ≥0∞)
    (T : ℕ → ℝ) (hT₀ : ∀ j, 0 ≤ T j) (hT : Tendsto T atTop (𝓝 0))
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hCost : ∀ᶠ j in atTop, cost j ≤
      ENNReal.ofReal (K₁ * ∫ x, hsSq
          (correctedTensor (I j).ρ (I j).A (r.s j) (r.y j) (r.a j) x) ∂round (I j).dim) +
      ENNReal.ofReal (K₂ * (r.s j)^2 * T j * ∫ x, ‖gradS (r.y j) x‖ ^ 2 ∂round (I j).dim)) :
    Tendsto (fun j => cost j / ENNReal.ofReal (r.s j)) atTop (𝓝 0) := by
  let Z j := ∫ x, hsSq (correctedTensor (I j).ρ (I j).A (r.s j) (r.y j) (r.a j) x)
    ∂round (I j).dim
  let Y j := ∫ x, ‖gradS (r.y j) x‖ ^ 2 ∂round (I j).dim
  let N j := normalDefect (I j).ρ (I j).A (r.a j)
  have hZ₀ (j : ℕ) : 0 ≤ Z j := integral_nonneg fun _ => sq_nonneg _
  have hY₀ (j : ℕ) : 0 ≤ Y j := integral_nonneg fun _ => sq_nonneg _
  have hN₀ (j : ℕ) : 0 ≤ N j := by
    have hd : 0 < (I j).dim := by have := (I j).dim_ge; omega
    exact normalDefect_nonneg hd (I j).pair (r.a j)
  have hZ : Tendsto (fun j => Z j / r.s j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (selected_response_corrected_tendsto I r).1
      (fun j => div_nonneg (hZ₀ j) (r.scale_pos j).le)
      (fun j => div_le_div_of_nonneg_right (le_add_of_nonneg_right (hN₀ j)) (r.scale_pos j).le)
  have hY : Tendsto (fun j => T j * (r.s j * Y j)) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun j => T j * C) atTop (𝓝 0) := by
      simpa only [zero_mul] using hT.mul_const C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun j => mul_nonneg (hT₀ j) (mul_nonneg (r.scale_pos j).le (hY₀ j)))
      (fun j => mul_le_mul_of_nonneg_left (selected_y_volume_gradient_le I r j) (hT₀ j))
  have hReal : Tendsto (fun j => K₁ * (Z j / r.s j) + K₂ * (T j * (r.s j * Y j))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hZ.const_mul K₁).add (hY.const_mul K₂)
  have hENN : Tendsto
      (fun j => ENNReal.ofReal (K₁ * (Z j / r.s j) + K₂ * (T j * (r.s j * Y j)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hENN
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hCost] with j hj
  have hj' := ENNReal.div_le_div_right hj (ENNReal.ofReal (r.s j))
  change cost j / ENNReal.ofReal (r.s j) ≤
    (ENNReal.ofReal (K₁ * Z j) + ENNReal.ofReal (K₂ * (r.s j)^2 * T j * Y j)) /
      ENNReal.ofReal (r.s j) at hj'
  have hj₀ : 0 ≤ K₂ * (r.s j)^2 * T j * Y j :=
    mul_nonneg (mul_nonneg (mul_nonneg hK₂ (sq_nonneg _)) (hT₀ j)) (hY₀ j)
  rw [← ENNReal.ofReal_add (mul_nonneg hK₁ (hZ₀ j)) hj₀,
    ← ENNReal.ofReal_div_of_pos (r.scale_pos j)] at hj'
  have hsEq : (K₁ * Z j + K₂ * (r.s j)^2 * T j * Y j) / r.s j =
      K₁ * (Z j / r.s j) + K₂ * (T j * (r.s j * Y j)) := by
    field_simp [(r.scale_pos j).ne']
  rwa [hsEq] at hj'

end YauGap.Endpoint
