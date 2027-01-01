module

public import Gap.Selection.FirstVariationError

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace YauGap.Selection

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable (ν : Measure S) (μ : Measure X) [SFinite ν] [SFinite μ]

/-- A fixed spatial test can meet a moving band for at most its
logarithmic occupation bound. No integrability in total log time is needed. -/
theorem integral_moving_band_test {B : Set (S × X)} (hB : MeasurableSet B)
    {M : ℝ} (hM : 0 ≤ M)
    (hOcc : ∀ᵐ x ∂μ, ν {r | (r,x) ∈ B} ≤ ENNReal.ofReal M)
    {f : X → ℝ} (hf : Measurable f) (hfI : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x) :
    let G r := ∫ x in {x | (r,x) ∈ B}, f x ∂μ
    Measurable G ∧ Integrable G ν ∧ (∫ r,G r ∂ν) ≤ M*(∫ x,f x ∂μ) := by
  let g : S × X → ℝ := B.indicator (fun z => f z.2)
  let G r := ∫ x in {x | (r,x) ∈ B}, f x ∂μ
  let p : S × X → ℝ≥0∞ := fun z => ENNReal.ofReal (g z)
  have hg : Measurable g := (hf.comp measurable_snd).indicator hB
  have hp : Measurable p := hg.ennreal_ofReal
  have hG r : MeasurableSet {x | (r,x) ∈ B} := hB.preimage (measurable_const.prodMk measurable_id)
  have hG₀ r : 0 ≤ G r := integral_nonneg (fun x => hf₀ x)
  have hFix r : G r = ∫ x,g (r,x) ∂μ := by
    change (∫ x in {x | (r,x) ∈ B},f x ∂μ) = _
    rw [← integral_indicator (hG r)]
    rfl
  have hgI (r : S) : Integrable (fun x => g (r,x)) μ := hfI.indicator (hG r)
  have hGs : Measurable G := by
    rw [funext hFix]
    exact (hg.stronglyMeasurable.integral_prod_right (f := fun r x => g (r,x))).measurable
  have hLin : (∫⁻ r, ENNReal.ofReal (G r) ∂ν) ≤
      ENNReal.ofReal (M*(∫ x,f x ∂μ)) := by
    calc
      _ = ∫⁻ r, ∫⁻ x, p (r,x) ∂μ ∂ν := by
        apply lintegral_congr
        intro r
        rw [hFix,ofReal_integral_eq_lintegral_ofReal (hgI r)]
        exact ae_of_all _ fun x => indicator_nonneg (fun z _ => hf₀ z.2) (r,x)
      _ = ∫⁻ x, ∫⁻ r, p (r,x) ∂ν ∂μ :=
        lintegral_lintegral_swap (f := fun r x => p (r,x)) hp.aemeasurable
      _ ≤ (∫⁻ x, ENNReal.ofReal (f x)*ENNReal.ofReal M ∂μ) := by
        apply lintegral_mono_ae
        filter_upwards [hOcc] with x hx
        let Bx := {r | (r,x) ∈ B}
        have hBx : MeasurableSet Bx := hB.preimage (measurable_id.prodMk measurable_const)
        have hEq : (fun r => p (r,x)) = Bx.indicator (fun _ => ENNReal.ofReal (f x)) := by
          funext r
          by_cases hr : (r,x) ∈ B <;> simp [p,g,Bx,hr]
        rw [hEq,lintegral_indicator_const hBx]
        gcongr
      _ = _ := by
        rw [lintegral_mul_const _ hf.ennreal_ofReal,← ofReal_integral_eq_lintegral_ofReal hfI (ae_of_all _ hf₀),
          ← ENNReal.ofReal_mul (integral_nonneg hf₀),mul_comm]
  have hInt : Integrable G ν := by
    refine ⟨hGs.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_def]
    simp only [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hG₀ _)]
    exact hLin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hGs,hInt,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hG₀)] at hLin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (integral_nonneg hf₀))).1 hLin

/-- Pairing a square-integrable source cost with the restriction of a
fixed test to one moving band. The occupation factor is under a square root. -/
theorem integral_moving_band_dual {B : Set (S × X)} (hB : MeasurableSet B)
    {M : ℝ} (hM : 0 ≤ M)
    (hOcc : ∀ᵐ x ∂μ, ν {r | (r,x) ∈ B} ≤ ENNReal.ofReal M)
    {f : X → ℝ} (hf : Measurable f) (hfI : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {g : S → ℝ} (hg : Integrable g ν) (hg₀ : ∀ᵐ r ∂ν, 0 ≤ g r) :
    let G r := ∫ x in {x | (r,x) ∈ B}, f x ∂μ
    Integrable (fun r => Real.sqrt (g r)*Real.sqrt (G r)) ν ∧
    (∫ r,Real.sqrt (g r)*Real.sqrt (G r) ∂ν) ≤
      Real.sqrt M*Real.sqrt (∫ r,g r ∂ν)*Real.sqrt (∫ x,f x ∂μ) := by
  obtain ⟨_,hI,h⟩ := integral_moving_band_test ν μ hB hM hOcc hf hfI hf₀
  obtain ⟨hJ,h'⟩ := integral_sqrt_mul_sqrt ν hg hI hg₀
    (ae_of_all _ fun r => integral_nonneg hf₀)
  refine ⟨hJ,h'.trans ?_⟩
  have hB' := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg (∫ r,g r ∂ν))
  rw [Real.sqrt_mul hM] at hB'
  exact hB'.trans_eq (by ring)

end YauGap.Selection
