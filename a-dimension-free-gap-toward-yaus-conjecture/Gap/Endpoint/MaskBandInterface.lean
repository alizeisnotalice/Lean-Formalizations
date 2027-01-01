module

public import Gap.Endpoint.RetainedBands
public import Gap.Angular.MaskCutoff
public import Gap.Angular.ActualMaskPointwise

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection
open scoped ContDiff ENNReal

/-- The natural labels above the fixed lower level agree with the integer
labels of the global scalar masks. -/
theorem amplitudeScale_sub_one_eq_level (i : ℕ) : amplitudeScale ((i : ℤ)-1) = amplitudeLevel i := by
  rw [amplitudeScale,amplitudeLevel,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_one]

/-- The literal cutoff from Section 5 equals the original amplitude on the
full central dyadic interval of each retained band. -/
theorem actual_amplitude_mask_eq_central {i j : ℕ} (hj : 0 < j) {a : ℝ}
    (ha : a ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)) :
    amplitudeMask dyadicAmplitudeCutoff j ((i : ℤ)-1) a = a := by
  have hi := amplitudeLevel_pos i
  have ha₀ := hi.trans_le ha.1
  have hR₁ := (one_le_div hi).mpr ha.1
  have hR₂ : a/amplitudeLevel i ≤ 2 := (div_le_iff₀ hi).mpr ha.2.le
  have hLog₀ : 0 ≤ Real.logb 2 (a/amplitudeLevel i) := Real.logb_nonneg (by norm_num) hR₁
  have hLog₁ : Real.logb 2 (a/amplitudeLevel i) ≤ 1 := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (div_pos ha₀ hi) hR₂
  have hj₁ : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  rw [amplitudeMask_formula ha₀.ne',amplitudeScale_sub_one_eq_level,abs_of_pos ha₀]
  have hInside : |Real.logb 2 (a/amplitudeLevel i)/(j : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hLog₀ (by positivity)),div_le_iff₀ (by positivity : (0:ℝ) < j),one_mul]
    exact hLog₁.trans hj₁
  rw [dyadicAmplitudeCutoff_one hInside,mul_one]

/-- The actual mask graph value agrees almost everywhere with the physical
amplitude on its retained set. -/
theorem physical_mask_eq_amplitude_on_band {n : ℕ} {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (i : ℕ) {j : ℕ} (hj : 0 < j) :
    let z := amplitudeMaskGraph dyadicAmplitudeCutoff_smooth (fun _ => dyadicAmplitudeCutoff_zero) hj ((i : ℤ)-1) ha
    ⇑(weightedH2Value p z) =ᵐ[(weighted ρ).restrict
      {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}] a := by
  let z := amplitudeMaskGraph dyadicAmplitudeCutoff_smooth (fun _ => dyadicAmplitudeCutoff_zero) hj ((i : ℤ)-1) ha
  let S := {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}
  have hS : MeasurableSet S := measurableSet_Ico.preimage ha.continuous.measurable
  have hz : ⇑(weightedH2Value p z) =ᵐ[weighted ρ]
      fun x => amplitudeMask dyadicAmplitudeCutoff j ((i : ℤ)-1) (a x) :=
    weightedH2Value_smooth_ae p ((amplitudeMask_smooth dyadicAmplitudeCutoff_smooth (fun _ => dyadicAmplitudeCutoff_zero) hj
      ((i : ℤ)-1)).comp ha)
  filter_upwards [ae_restrict_of_ae (s := S) hz,ae_restrict_mem hS] with x hx hy
  change weightedH2Value p z x = a x
  exact hx.trans (actual_amplitude_mask_eq_central hj hy)

end YauGap.Endpoint
