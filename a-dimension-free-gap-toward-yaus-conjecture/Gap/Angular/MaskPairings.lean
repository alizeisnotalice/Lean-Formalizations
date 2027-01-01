module

public import Gap.Angular.MaskOverlap

open MeasureTheory Filter

@[expose] public section

namespace YauGap

/-- The multiplier alone in the amplitude mask; at amplitude zero its value
is multiplied by zero in every use of the original masked input. -/
noncomputable def cutoffMultiplier (χ : ℝ → ℝ) (j : ℕ) (l : ℤ) (a : ℝ) : ℝ :=
  χ ((Real.logb 2 |a| - l) / j)

theorem amplitudeMask_eq_mul (χ : ℝ → ℝ) (j : ℕ) (l : ℤ) (a : ℝ) :
    amplitudeMask χ j l a = a * cutoffMultiplier χ j l a := by
  by_cases ha : a = 0 <;> simp [amplitudeMask, cutoffMultiplier, ha]

theorem cutoffMultipliers_weighted_diff_sq_le {χ : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzWith L χ) (hsupport : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (s : Finset ℤ) (v w : ℝ) :
    |v*w| * (∑ l ∈ s, (cutoffMultiplier χ j l v - cutoffMultiplier χ j l w)^2) ≤
      (40 * (L : ℝ)^2 / (j * (Real.log 2)^2)) * (v-w)^2 := by
  have hb := mul_le_mul_of_nonneg_left
    (sum_cutoff_diff_sq_le hL hsupport hj s (Real.logb 2 |v|) (Real.logb 2 |w|)) (abs_nonneg (v*w))
  have hlog := abs_logWeight_le_gap v w
  have ht : 0 ≤ 10 * (L : ℝ)^2 / (j * (Real.log 2)^2) := by positivity
  have he := mul_le_mul_of_nonneg_left hlog ht
  unfold cutoffMultiplier
  calc
    _ ≤ |v*w| * ((10 * (L : ℝ)^2 / j) * (Real.logb 2 |v| - Real.logb 2 |w|)^2) := hb
    _ = (10 * (L : ℝ)^2 / (j * (Real.log 2)^2)) *
          (|v*w| * (Real.log |v| - Real.log |w|)^2) := by
        rw [Real.logb, Real.logb, ← sub_div, div_pow]
        ring
    _ ≤ _ := by convert he using 1; ring

/-- The exact average-of-square-lengths replacement in a symmetric Markov
pairing, prior to integration. -/
theorem amplitudeMask_pairing_error_eq (χ : ℝ → ℝ) (j : ℕ) (s : Finset ℤ) (v w : ℝ) :
    (∑ l ∈ s, amplitudeMask χ j l v * amplitudeMask χ j l w) -
      (v*w/2) * ((∑ l ∈ s, (cutoffMultiplier χ j l v)^2) +
        (∑ l ∈ s, (cutoffMultiplier χ j l w)^2)) =
    -(v*w/2) * (∑ l ∈ s, (cutoffMultiplier χ j l v - cutoffMultiplier χ j l w)^2) := by
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  simp only [amplitudeMask_eq_mul]
  ring

theorem amplitudeMask_pairing_error_le {χ : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzWith L χ) (hsupport : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (s : Finset ℤ) (v w : ℝ) :
    |(∑ l ∈ s, amplitudeMask χ j l v * amplitudeMask χ j l w) -
      (v*w/2) * ((∑ l ∈ s, (cutoffMultiplier χ j l v)^2) +
        (∑ l ∈ s, (cutoffMultiplier χ j l w)^2))| ≤
    (20 * (L : ℝ)^2 / (j * (Real.log 2)^2)) * (v-w)^2 := by
  rw [amplitudeMask_pairing_error_eq, abs_mul, abs_neg, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
    abs_of_nonneg (Finset.sum_nonneg (fun l _ ↦ sq_nonneg (cutoffMultiplier χ j l v -
      cutoffMultiplier χ j l w)))]
  have h := cutoffMultipliers_weighted_diff_sq_le hL hsupport hj s v w
  have hh := mul_le_mul_of_nonneg_right h (by norm_num : 0 ≤ (1/2 : ℝ))
  convert hh using 1 <;> ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integrated Markov-pairing error. No regularity, boundedness or lower
bound on the signed amplitudes is used beyond integrability of the pairings. -/
theorem integrated_amplitudeMask_pairing_error_le (μ : Measure Ω)
    (v w : Ω → ℝ) {χ : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzWith L χ) (hsupport : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (s : Finset ℤ)
    (herr : Integrable (fun a ↦
      (∑ l ∈ s, amplitudeMask χ j l (v a) * amplitudeMask χ j l (w a)) -
        (v a*w a/2) * ((∑ l ∈ s, (cutoffMultiplier χ j l (v a))^2) +
          (∑ l ∈ s, (cutoffMultiplier χ j l (w a))^2))) μ)
    (hgap : Integrable (fun a ↦ (v a - w a)^2) μ) :
    |∫ a, (∑ l ∈ s, amplitudeMask χ j l (v a) * amplitudeMask χ j l (w a)) -
        (v a*w a/2) * ((∑ l ∈ s, (cutoffMultiplier χ j l (v a))^2) +
          (∑ l ∈ s, (cutoffMultiplier χ j l (w a))^2)) ∂μ| ≤
      (20 * (L : ℝ)^2 / (j * (Real.log 2)^2)) * ∫ a, (v a - w a)^2 ∂μ := by
  rw [← integral_const_mul]
  calc
    _ ≤ _ := abs_integral_le_integral_abs
    _ ≤ _ := integral_mono_ae herr.abs (hgap.const_mul _) (Eventually.of_forall fun a ↦
      amplitudeMask_pairing_error_le hL hsupport hj s (v a) (w a))

end YauGap
