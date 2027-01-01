module

public import Gap.Moving.ScaleRates
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace YauGap.Moving

/-- Slope of the smooth upper cutoff. The transition is confined to
`[1/2,3/2]` and has integral `1/2`. -/
def saturationSlope (r : ℝ) : ℝ := 1 - Real.smoothTransition (r - 1/2)

/-- The smooth nondecreasing concave cutoff used in the positive heat scale. -/
def heatCutoff (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, saturationSlope t

theorem saturationSlope_smooth : ContDiff ℝ ∞ saturationSlope :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem saturationSlope_nonneg (r : ℝ) : 0 ≤ saturationSlope r :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem hasDerivAt_heatCutoff (r : ℝ) : HasDerivAt heatCutoff (saturationSlope r) r :=
  intervalIntegral.integral_hasDerivAt_right
    (saturationSlope_smooth.continuous.intervalIntegrable _ _)
    saturationSlope_smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    saturationSlope_smooth.continuous.continuousAt

theorem heatCutoff_monotone : Monotone heatCutoff := by
  intro x y hxy
  have h₁ := saturationSlope_smooth.continuous.intervalIntegrable (μ := volume) 0 x
  have h₂ := saturationSlope_smooth.continuous.intervalIntegrable (μ := volume) x y
  have h₃ := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  have hp := intervalIntegral.integral_nonneg (μ := volume) hxy (fun t _ => saturationSlope_nonneg t)
  unfold heatCutoff
  linarith only [h₃, hp]

theorem heatCutoff_eq_id {r : ℝ} (hr : 0 ≤ r) (hsmall : r ≤ 1/2) :
    heatCutoff r = r := by
  have he : (∫ t in (0 : ℝ)..r, saturationSlope t) = ∫ _ in (0 : ℝ)..r, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr] at ht
    have ht' : t - 1/2 ≤ 0 := sub_nonpos.mpr (ht.2.trans hsmall)
    change 1 - Real.smoothTransition (t - 1/2) = 1
    rw [Real.smoothTransition.zero_of_nonpos ht', sub_zero]
  simpa [heatCutoff] using he

private theorem smoothTransition_pair (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  have hpos := Real.smoothTransition.pos_denom x
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
    div_self hpos.ne']

private theorem smoothTransition_integral :
    (∫ t in (0 : ℝ)..1, Real.smoothTransition t) = 1 / 2 := by
  have h₁ := Real.smoothTransition.continuous.intervalIntegrable (μ := volume) 0 1
  have h₂ : (∫ t in (0 : ℝ)..1, Real.smoothTransition (1 - t)) =
      ∫ t in (0 : ℝ)..1, Real.smoothTransition t := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) Real.smoothTransition 1)
  have hsum : (∫ t in (0 : ℝ)..1, Real.smoothTransition t) +
      (∫ t in (0 : ℝ)..1, Real.smoothTransition (1 - t)) = 1 := by
    have h₂int : IntervalIntegrable (fun t => Real.smoothTransition (1 - t)) volume 0 1 :=
      (Real.smoothTransition.continuous.comp
        ((continuous_const (y := (1 : ℝ))).sub continuous_id)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add h₁ h₂int]
    simp_rw [smoothTransition_pair]
    simp
  linarith only [h₂, hsum]

theorem heatCutoff_eq_one {r : ℝ} (hr : 3/2 ≤ r) : heatCutoff r = 1 := by
  have hA : (∫ t in (0 : ℝ)..1/2, saturationSlope t) = 1 / 2 :=
    heatCutoff_eq_id (by norm_num) le_rfl
  have hB : (∫ t in (1/2 : ℝ)..3/2, saturationSlope t) = 1 / 2 := by
    unfold saturationSlope
    have hSub : IntervalIntegrable (fun t => Real.smoothTransition (t - 1/2)) volume (1/2) (3/2) :=
      (Real.smoothTransition.continuous.comp
        (continuous_id.sub (continuous_const (y := (1/2 : ℝ))))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ))) hSub,
      intervalIntegral.integral_comp_sub_right]
    norm_num only [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, sub_self]
    rw [smoothTransition_integral, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hC : (∫ t in (3/2 : ℝ)..r, saturationSlope t) = 0 := by
    calc
      _ = ∫ t in (3/2 : ℝ)..r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hr] at ht
        have ht' : 1 ≤ t - 1/2 := by linarith only [ht.1]
        change 1 - Real.smoothTransition (t - 1/2) = 0
        rw [Real.smoothTransition.one_of_one_le ht', sub_self]
      _ = 0 := intervalIntegral.integral_zero
  have hAB := intervalIntegral.integral_add_adjacent_intervals
    (saturationSlope_smooth.continuous.intervalIntegrable (μ := volume) 0 (1/2))
    (saturationSlope_smooth.continuous.intervalIntegrable (μ := volume) (1/2) (3/2))
  have hABC := intervalIntegral.integral_add_adjacent_intervals
    (saturationSlope_smooth.continuous.intervalIntegrable (μ := volume) 0 (3/2))
    (saturationSlope_smooth.continuous.intervalIntegrable (μ := volume) (3/2) r)
  unfold heatCutoff
  linarith only [hA, hB, hC, hAB, hABC]

theorem heatCutoff_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ heatCutoff r := by
  have h := heatCutoff_monotone hr
  rwa [heatCutoff_eq_id le_rfl (by norm_num)] at h

theorem heatCutoff_le_one (r : ℝ) : heatCutoff r ≤ 1 := by
  by_cases h : 3/2 ≤ r
  · rw [heatCutoff_eq_one h]
  · exact (heatCutoff_monotone (le_of_not_ge h)).trans_eq (heatCutoff_eq_one le_rfl)

end YauGap.Moving
