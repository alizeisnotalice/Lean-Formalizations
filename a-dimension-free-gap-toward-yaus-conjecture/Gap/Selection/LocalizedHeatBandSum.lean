module

public import Gap.Selection.LocalizedHeatOccupation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace YauGap.Selection

variable {A X J : Type*} [MeasurableSpace A] [MeasurableSpace X] [Countable J]
variable (ν : Measure A) (μ : Measure X) [SFinite ν] [SFinite μ]

/-- Countably many bandwise dual pairings can be summed before integrating
over logarithmic time. The scalar coefficients are the summable
off-support gains and the occupation constant is common to every band. -/
theorem integral_moving_band_dual_sum_integrable {B : J → Set (A × X)} (hB : ∀ j, MeasurableSet (B j))
    {M : ℝ} (hM : 0 ≤ M)
    (hOcc : ∀ j, ∀ᵐ x ∂μ, ν {r | (r,x) ∈ B j} ≤ ENNReal.ofReal M)
    {f : X → ℝ} (hf : Measurable f) (hfI : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {g : A → ℝ} (hg : Integrable g ν) (hg₀ : ∀ᵐ r ∂ν, 0 ≤ g r)
    {w : J → ℝ} (hw : Summable w) (hw₀ : ∀ j, 0 ≤ w j)
    {F : J → A → ℝ} (hMeas : ∀ j, AEStronglyMeasurable (F j) ν)
    (hF : ∀ j, ∀ᵐ r ∂ν, |F j r| ≤ w j *
      (Real.sqrt (g r)*Real.sqrt (∫ x in {x | (r,x) ∈ B j}, f x ∂μ))) :
    HasFiniteIntegral (fun r => ∑' j,F j r) ν ∧
    |∫ r, ∑' j,F j r ∂ν| ≤
      (∑' j,w j)*(Real.sqrt M*Real.sqrt (∫ r,g r ∂ν)*Real.sqrt (∫ x,f x ∂μ)) := by
  let G j r := ∫ x in {x | (r,x) ∈ B j}, f x ∂μ
  let H := Real.sqrt M*Real.sqrt (∫ r,g r ∂ν)*Real.sqrt (∫ x,f x ∂μ)
  have hBound (j : J) := integral_moving_band_dual ν μ (hB j) hM (hOcc j) hf hfI hf₀ hg hg₀
  have hI (j : J) : Integrable (F j) ν :=
    ((hBound j).1.const_mul (w j)).mono' (hMeas j) (by simpa only [Real.norm_eq_abs] using hF j)
  have hC (j : J) : (∫ r,‖F j r‖ ∂ν) ≤ w j * H := by
    have h := integral_mono_ae (hI j).norm ((hBound j).1.const_mul (w j))
      (by
        filter_upwards [hF j] with r hr
        change ‖F j r‖ ≤ _
        simpa only [Real.norm_eq_abs] using hr)
    change (∫ r,‖F j r‖ ∂ν) ≤ ∫ r,w j*(Real.sqrt (g r)*Real.sqrt (G j r)) ∂ν at h
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hBound j).2 (hw₀ j))
  have hS : Summable (fun j => ∫ r,‖F j r‖ ∂ν) :=
    hw.mul_right H |>.of_nonneg_of_le (fun j => integral_nonneg (fun r => norm_nonneg (F j r))) hC
  refine ⟨?_,?_⟩
  · have hn (j : J) : ∫⁻ r, ‖F j r‖ₑ ∂ν = ‖∫ r, ‖F j r‖ ∂ν‖ₑ := by
      dsimp [eNorm]
      rw [lintegral_coe_eq_integral _ (hI j).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
        Real.norm_eq_abs]
      congr 1
      exact (abs_of_nonneg (integral_nonneg (fun r => abs_nonneg (F j r)))).symm
    have hfin : ∑' j, ∫⁻ r, ‖F j r‖ₑ ∂ν ≠ ∞ := by
      rw [funext hn]
      exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hS.abs)
    change (∫⁻ r, ‖∑' j,F j r‖ₑ ∂ν) < ∞
    apply lt_of_le_of_lt (lintegral_mono (fun r => eNorm_tsum_le_tsum_eNorm)) ?_
    rw [lintegral_tsum (fun j => (hI j).1.aemeasurable.eNorm)]
    exact lt_top_iff_ne_top.2 hfin
  rw [← integral_tsum_of_summable_integral_norm hI hS,← Real.norm_eq_abs]
  have he (j : J) : ‖∫ r,F j r ∂ν‖ ≤ ∫ r,‖F j r‖ ∂ν := norm_integral_le_integral_norm _
  calc
    _ ≤ ∑' j,‖∫ r,F j r ∂ν‖ :=
      norm_tsum_le_tsum_norm (hS.of_nonneg_of_le (fun _ => norm_nonneg _) he)
    _ ≤ (∑' j,w j*H) :=
      (hS.of_nonneg_of_le (fun _ => norm_nonneg _) he).tsum_le_tsum (fun j => (he j).trans (hC j)) (hw.mul_right H)
    _ = _ := tsum_mul_right

theorem integral_moving_band_dual_sum {B : J → Set (A × X)} (hB : ∀ j, MeasurableSet (B j))
    {M : ℝ} (hM : 0 ≤ M)
    (hOcc : ∀ j, ∀ᵐ x ∂μ, ν {r | (r,x) ∈ B j} ≤ ENNReal.ofReal M)
    {f : X → ℝ} (hf : Measurable f) (hfI : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {g : A → ℝ} (hg : Integrable g ν) (hg₀ : ∀ᵐ r ∂ν, 0 ≤ g r)
    {w : J → ℝ} (hw : Summable w) (hw₀ : ∀ j, 0 ≤ w j)
    {F : J → A → ℝ} (hMeas : ∀ j, AEStronglyMeasurable (F j) ν)
    (hF : ∀ j, ∀ᵐ r ∂ν, |F j r| ≤ w j *
      (Real.sqrt (g r)*Real.sqrt (∫ x in {x | (r,x) ∈ B j}, f x ∂μ))) :
    |∫ r, ∑' j,F j r ∂ν| ≤
      (∑' j,w j)*(Real.sqrt M*Real.sqrt (∫ r,g r ∂ν)*Real.sqrt (∫ x,f x ∂μ)) :=
  (integral_moving_band_dual_sum_integrable ν μ hB hM hOcc hf hfI hf₀ hg hg₀ hw hw₀ hMeas hF).2

end YauGap.Selection
