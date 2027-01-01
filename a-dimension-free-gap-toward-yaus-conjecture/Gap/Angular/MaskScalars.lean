module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

open MeasureTheory

@[expose] public section

namespace YauGap

/-- Integer-labelled dyadic amplitude scale. -/
noncomputable def amplitudeScale (l : ℤ) : ℝ := (2 : ℝ) ^ l

/-- Scalar mask with its zero value built into the definition. -/
noncomputable def amplitudeMask (χ : ℝ → ℝ) (j : ℕ) (l : ℤ) (a : ℝ) : ℝ :=
  if a = 0 then 0 else a * χ ((Real.logb 2 |a| - l) / j)

theorem amplitudeScale_pos (l : ℤ) : 0 < amplitudeScale l := by
  unfold amplitudeScale
  positivity

theorem amplitudeMask_formula {χ : ℝ → ℝ} {j : ℕ} {l : ℤ} {a : ℝ} (ha : a ≠ 0) :
    amplitudeMask χ j l a = a * χ (Real.logb 2 (|a| / amplitudeScale l) / j) := by
  simp only [amplitudeMask, ite_eq_right ha]
  rw [Real.logb_div (abs_ne_zero.mpr ha) (amplitudeScale_pos _).ne', amplitudeScale,
    ← Real.rpow_intCast, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
    Real.logb_self_eq_one (by norm_num), mul_one]

theorem responseMultiplier_defect (x : ℝ) (hx : 0 ≤ x) :
    (1 + x) * (8 * x / (1 + x)^3 - 1)^2 ≤ 4 * ((x - 1)^2 / (1 + x)) := by
  have hp : 0 < 1 + x := by positivity
  have hfactor : 8 * x / (1 + x)^3 - 1 =
      -(x - 1) * (x^2 + 4 * x - 1) / (1 + x)^3 := by
    field_simp
    ring
  have hquad : |x^2 + 4 * x - 1| ≤ 2 * (1 + x)^2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hquadSq : (x^2 + 4 * x - 1)^2 ≤ 4 * (1 + x)^4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hquad 2
    rw [sq_abs] at h
    linarith only [h]
  rw [hfactor, ← mul_div_assoc]
  apply (le_div_iff₀ hp).2
  have hmult := mul_le_mul_of_nonneg_left hquadSq (sq_nonneg (x - 1))
  field_simp
  nlinarith only [hmult]

theorem logWeight_le_gap {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    v * w * (Real.log v - Real.log w)^2 ≤ 4 * (v - w)^2 := by
  have step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
      x * y * (Real.log y - Real.log x)^2 ≤ 4 * (y - x)^2 := by
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
    have hxs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hys : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hlogs : Real.log y - Real.log x =
        2 * Real.log (Real.sqrt y / Real.sqrt x) := by
      rw [Real.log_div hsy.ne' hsx.ne', ← hxs, ← hys, Real.log_pow, Real.log_pow]
      norm_num
      ring
    have hmul : 0 ≤ Real.sqrt x * (Real.log y - Real.log x) :=
      mul_nonneg hsx.le (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn hx hy hxy))
    have hbound : Real.sqrt x * (Real.log y - Real.log x) ≤
        2 * (Real.sqrt y - Real.sqrt x) := by
      rw [hlogs]
      have hh := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hsy hsx)) hsx.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hsx.ne'] at hh
      linarith
    have hbound' : Real.sqrt y * (Real.sqrt x * (Real.log y - Real.log x)) ≤
        2 * (y - x) := by
      calc
        _ ≤ Real.sqrt y * (2 * (Real.sqrt y - Real.sqrt x)) :=
          mul_le_mul_of_nonneg_left hbound hsy.le
        _ ≤ _ := by
          have hh := mul_nonneg hsx.le (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy))
          nlinarith
    have hsq := pow_le_pow_left₀ (mul_nonneg hsy.le hmul) hbound' 2
    simpa only [mul_pow, hxs, hys, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_left_comm, mul_assoc] using hsq
  rcases le_total v w with hvw | hwv
  · convert step hv hw hvw using 1 <;> ring
  · rw [mul_comm v w]
    exact step hw hv hwv

/-- The scalar pointwise comparison used under symmetric Markov pairings.
The multiplication by the two amplitudes gives the zero cases directly. -/
theorem abs_logWeight_le_gap (v w : ℝ) :
    |v * w| * (Real.log |v| - Real.log |w|)^2 ≤ 4 * (v - w)^2 := by
  by_cases hv : v = 0
  · simp [hv]; positivity
  by_cases hw : w = 0
  · simp [hw]; positivity
  rw [abs_mul]
  calc
    _ ≤ 4 * (|v| - |w|)^2 := logWeight_le_gap (abs_pos.mpr hv) (abs_pos.mpr hw)
    _ ≤ _ := by
      rw [← sq_abs (|v| - |w|), ← sq_abs (v - w)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub v w) 2) (by norm_num)

/-- On the spectral half-line the error multiplier in (5.3) controls the mass
and scaled volume Dirichlet energy of the error simultaneously. -/
theorem responseMultiplier_defect_integral {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) {x : α → ℝ} (hx : ∀ᵐ a ∂μ, 0 ≤ x a)
    (h₁ : MeasureTheory.Integrable
      (fun a ↦ (1 + x a) * (8 * x a / (1 + x a)^3 - 1)^2) μ)
    (h₂ : MeasureTheory.Integrable (fun a ↦ (x a - 1)^2 / (1 + x a)) μ) :
    (∫ a, (1 + x a) * (8 * x a / (1 + x a)^3 - 1)^2 ∂μ) ≤
      4 * ∫ a, (x a - 1)^2 / (1 + x a) ∂μ := by
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono_ae h₁ (h₂.const_mul 4)
    (hx.mono fun a ha ↦ responseMultiplier_defect (x a) ha)

end YauGap
