module

public import Gap.Endpoint.DefectCutoffExterior
public import Gap.Endpoint.PhysicalCutoffComposition
public import Gap.Endpoint.DyadicTimeMeasure

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Mixed Geometry Moving Selection
open scoped ENNReal ContDiff

/-- The support of the physical weak test and its exterior derivative
lies on the same positive-level second marker. -/
theorem defect_cutoff_and_wedge_zero {n : ℕ}
    (χ Φ ζ : ℝ → ℝ) (F J H : RoundDomain n) (p : Amb n → ℝ)
    (hχ : ∀ y, 0 ≤ χ y) {a : ℝ} (hχ₀ : ∀ y ≤ a, χ y=0)
    (x : Amb n) (hx : roundH2Value F x ≤ a) :
    defectCutoffGradient χ F p x = 0 ∧
      wedgeComponents (defectCoefficientGradient Φ ζ J H x) (defectCutoffGradient χ F p x) = 0 := by
  have h0 := hχ₀ _ hx
  have h1 := nonnegative_cutoff_deriv_zero hχ h0
  have he : defectCutoffGradient χ F p x = 0 := by
    simp [defectCutoffGradient,weakProfileGradient,weakProfile,h0,h1]
  refine ⟨he,?_⟩
  rw [he]
  unfold wedgeComponents
  have hZ : (innerSL ℝ (defectCoefficientGradient Φ ζ J H x)).smulRight
      (0 : Amb n) = 0 := by ext1 y; simp
  rw [hZ,map_zero]

/-- The unweighted threshold support overlap in (P:18) is exactly a
bound on the measure of active dyadic time labels. -/
theorem dyadic_threshold_overlap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : Finset ℕ) (T : ℝ) (F : X × (ℕ × ℝ) → ℝ) (hF : Measurable F)
    {a C : ℝ} (ha : 0 < a) (_hC : 0 ≤ C)
    (hO : ∀ᵐ x ∂μ, (∑ i ∈ I,∫⁻ t,ENNReal.ofReal (F (x,i,t)) ∂logTime T) ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂μ, dyadicLogTime I T {t | a < F (x,t)} ≤ ENNReal.ofReal (C/a) := by
  filter_upwards [hO] with x hx
  let L := {t : ℕ × ℝ | a < F (x,t)}
  have hL : MeasurableSet L :=
    measurableSet_lt measurable_const (hF.comp (measurable_const.prodMk measurable_id))
  have hDom : L.indicator (1 : ℕ × ℝ → ℝ≥0∞) ≤
      fun t => ENNReal.ofReal a⁻¹ * ENNReal.ofReal (F (x,t)) := by
    intro t
    by_cases ht : t ∈ L
    · rw [indicator_of_mem ht]
      have ht' : a < F (x,t) := ht
      change (1:ℝ≥0∞) ≤ ENNReal.ofReal a⁻¹*ENNReal.ofReal (F (x,t))
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact (inv_mul_cancel₀ ha.ne').symm.le.trans (mul_le_mul_of_nonneg_left ht'.le (inv_nonneg.mpr ha.le))
    · rw [indicator_of_notMem ht]
      exact bot_le
  have hF' : Measurable (fun t : ℕ × ℝ => ENNReal.ofReal (F (x,t))) :=
    (hF.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  calc
    _ = ∫⁻ t,L.indicator (1 : ℕ × ℝ → ℝ≥0∞) t ∂dyadicLogTime I T :=
      (lintegral_indicator_one hL).symm
    _ ≤ _ := (lintegral_mono hDom).trans ?_
  rw [lintegral_const_mul _ hF',lintegral_dyadic_logTime I T _ hF']
  exact (mul_le_mul' le_rfl hx).trans_eq (by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]; congr 1; ring)

end YauGap.Endpoint
