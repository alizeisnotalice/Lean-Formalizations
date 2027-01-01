module

public import Gap.Endpoint.ActualTemporalActivation

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter Set MeasureTheory Selection
open scoped ENNReal

variable {n : ℕ}

/-- The lower activation mass from the true terminal heat-density
discard, summed over the original finite list in its actual log-time
measure. The discarded loss is linear in the same list weights. -/
theorem actual_activation_mass_after_density_discard
    {ι : Type*} (hn : 0 < n) (τ : Measure (Amb n)) [IsFiniteMeasure τ]
    (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) (I : Finset ι) (m : ι → ℝ≥0∞)
    (Y : ι → Set (Amb n)) (hY : ∀ i ∈ I, MeasurableSet (Y i))
    (W : ι → Amb n → ℝ) (B : ι → ℝ) (hB : ∀ i ∈ I, ∀ᵐ x ∂τ, W i x ≤ B i)
    {T C w₀ : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hw₀ : 0 < w₀)
    (hW : ∀ i ∈ I, ∀ᵐ x ∂τ.restrict (Y i), w₀ ≤ W i x)
    (u : ι → ℝ → Amb n → ℝ≥0∞) (hu : ∀ i, Measurable (Function.uncurry (u i)))
    (L : ℝ≥0∞)
    (hCross : ∀ i ∈ I, ∀ x ∈ Y i,
      C < firstVariationDensity (τ.withDensity (fun y => ENNReal.ofReal (W i y))) T x →
        L ≤ logTime T {t | u i t x = 1}) :
    L*(∑ i ∈ I, m i*τ (Y i)) ≤
      (∑ i ∈ I, m i * ∫⁻ t, ∫⁻ x, (u i t x)^2 ∂τ ∂logTime T) +
        L*(∑ i ∈ I, m i)*ENNReal.ofReal (C/w₀) := by
  let σ i := τ.withDensity (fun y => ENNReal.ofReal (W i y))
  let bad i := {x | firstVariationDensity (σ i) T x ≤ C}
  let good i := Y i \ bad i
  have hFinite (i : ι) (hi : i ∈ I) : IsFiniteMeasure (σ i) := by
    have h := hB i hi
    have hDom : σ i univ ≤ ENNReal.ofReal (B i) * τ univ := by
      rw [show σ i univ = _ from withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← lintegral_const]
      exact lintegral_mono_ae (h.mono fun _ hb => ENNReal.ofReal_le_ofReal hb)
    exact ⟨hDom.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top τ _))⟩
  have hBad (i : ι) (hi : i ∈ I) : MeasurableSet (bad i) := by
    let _ := hFinite i hi
    have hσ : ∀ᵐ x ∂σ i, ‖x‖ = Real.sqrt n := (withDensity_absolutelyContinuous τ _) hτ
    exact measurableSet_le (firstVariationDensity_smooth hn hσ hT).continuous.measurable measurable_const
  have hG (i : ι) (hi : i ∈ I) : MeasurableSet (good i) := (hY i hi).diff (hBad i hi)
  have hGcross (i : ι) (hi : i ∈ I) (x : Amb n) (hx : x ∈ good i) :
      L ≤ logTime T {t | u i t x = 1} := hCross i hi x hx.1 (lt_of_not_ge hx.2)
  have hLower := activation_mass_lower τ I m T u good L hu hG hGcross
  have hError (i : ι) (hi : i ∈ I) : τ (Y i ∩ bad i) ≤ ENNReal.ofReal (C/w₀) := by
    have h := low_final_round_heat_discard hn τ hτ (B := B i) (hB i hi)
      (hY i hi) hw₀ hT hC (hW i hi)
    change τ.real (Y i ∩ bad i) ≤ C/w₀ at h
    have hh := ENNReal.ofReal_le_ofReal h
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top τ _)] at hh
  have hMass (i : ι) (hi : i ∈ I) :
      τ (Y i) ≤ τ (good i) + ENNReal.ofReal (C/w₀) := by
    have hPart : good i ∪ (Y i ∩ bad i) = Y i := by
      ext x
      simp [good]
    rw [← hPart]
    exact (measure_union_le _ _).trans (add_le_add le_rfl (hError i hi))
  have hList : (∑ i ∈ I, m i*τ (Y i)) ≤
      (∑ i ∈ I, m i*τ (good i)) + (∑ i ∈ I, m i)*ENNReal.ofReal (C/w₀) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    exact (mul_le_mul_of_nonneg_left (hMass i hi) (zero_le : 0 ≤ m i)).trans_eq (mul_add _ _ _)
  have hMul := mul_le_mul_of_nonneg_left hList (zero_le : 0 ≤ L)
  rw [mul_add,← mul_assoc] at hMul
  exact hMul.trans (add_le_add hLower le_rfl)

end YauGap.Endpoint
