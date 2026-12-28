module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The exact degree-one extremizer for all positive exponents. -/

noncomputable section

open Real MeasureTheory
open scoped Interval

namespace R552

/-- (a+bz) on the circle, with (z=e^{2it}). -/
def linearCirclePolynomial (a b : ℂ) (t : ℝ) : ℂ :=
  a + b * Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)

/-- The probability arclength mean of (|a+bz|^p), with the angle doubled. -/
def linearCircleMean (p : ℝ) (a b : ℂ) : ℝ :=
  (∫ t in -(π / 2)..π / 2, ‖linearCirclePolynomial a b t‖ ^ p) / π

/-- The probability arclength mean of (|(1+z)/2|^p). -/
def cosineCircleMean (p : ℝ) : ℝ :=
  (∫ t in -(π / 2)..π / 2, |cos t| ^ p) / π

private theorem continuous_linearCirclePolynomial (a b : ℂ) :
    Continuous (linearCirclePolynomial a b) :=
  continuous_const.add (continuous_const.mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)))

private theorem continuous_cosine_power {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun t : ℝ => |cos t| ^ p) :=
  continuous_cos.abs.rpow_const (fun _ => Or.inr hp)

private theorem continuous_linearCirclePower {p : ℝ} (hp : 0 ≤ p) (a b : ℂ) :
    Continuous (fun t : ℝ => ‖linearCirclePolynomial a b t‖ ^ p) :=
  (continuous_linearCirclePolynomial a b).norm.rpow_const (fun _ => Or.inr hp)

private theorem rotated_linear (a b : ℂ) (t : ℝ) :
    Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * linearCirclePolynomial a b t =
      a * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) +
        b * Complex.exp ((t : ℂ) * Complex.I) := by
  rw [linearCirclePolynomial]
  push_cast
  calc
    _ = a * Complex.exp (-(t : ℂ) * Complex.I) +
        b * (Complex.exp (-(t : ℂ) * Complex.I) *
          Complex.exp (2 * (t : ℂ) * Complex.I)) := by ring
    _ = _ := by
      rw [← Complex.exp_add, show -(t : ℂ) * Complex.I + 2 * (t : ℂ) * Complex.I =
        (t : ℂ) * Complex.I by ring]

/-- The real part after the unit-modulus rotation used in the degree-one argument. -/
theorem linearCirclePolynomial_rotated_re {a b : ℂ} (hab : a + b = 1) (t : ℝ) :
    (Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * linearCirclePolynomial a b t).re =
      cos t - 2 * b.im * sin t := by
  have hre : a.re + b.re = 1 := by simpa using congrArg Complex.re hab
  have him : a.im + b.im = 0 := by simpa using congrArg Complex.im hab
  rw [rotated_linear]
  simp only [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg]
  linear_combination cos t * hre + sin t * him

private theorem shifted_cosine_integral (p s : ℝ) :
    (∫ t in -(π / 2)..π / 2, |cos (t - s)| ^ p) =
      ∫ t in -(π / 2)..π / 2, |cos t| ^ p := by
  let f : ℝ → ℝ := fun t => |cos t| ^ p
  have periodic : Function.Periodic f π := by
    intro t
    change |cos (t + π)| ^ p = |cos t| ^ p
    rw [cos_add_pi, abs_neg]
  change (∫ t in -(π / 2)..π / 2, f (t - s)) = ∫ t in -(π / 2)..π / 2, f t
  rw [intervalIntegral.integral_comp_sub_right]
  have hi := periodic.intervalIntegral_add_eq (-(π / 2) - s) (-(π / 2))
  convert hi using 2 <;> ring

/-- Every normalized affine polynomial has at least the cosine circle mean. -/
theorem linearCircleMean_lower {p : ℝ} (hp : 0 < p) {a b : ℂ} (hab : a + b = 1) :
    cosineCircleMean p ≤ linearCircleMean p a b := by
  let c : ℝ := -2 * b.im
  let A : ℝ := √(1 + c ^ 2)
  let s : ℝ := arctan c
  have hA : 1 ≤ A := by
    dsimp [A]
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg c])
  have hAz : A ≠ 0 := by linarith
  have hcos : A * cos s = 1 := by
    rw [show s = arctan c from rfl, cos_arctan, ← show A = √(1 + c ^ 2) from rfl]
    field_simp
  have hsin : A * sin s = c := by
    rw [show s = arctan c from rfl, sin_arctan, ← show A = √(1 + c ^ 2) from rfl]
    field_simp
  have hrepr (t : ℝ) : A * cos (t - s) = cos t - 2 * b.im * sin t := by
    calc
      A * cos (t - s) = cos t * (A * cos s) + sin t * (A * sin s) := by rw [cos_sub]; ring
      _ = _ := by rw [hcos, hsin]; dsimp [c]; ring
  have hpoint (t : ℝ) : |cos (t - s)| ^ p ≤ ‖linearCirclePolynomial a b t‖ ^ p := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
    calc
      |cos (t - s)| ≤ A * |cos (t - s)| := by nlinarith [abs_nonneg (cos (t - s))]
      _ = |A * cos (t - s)| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ A)]
      _ = |(Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * linearCirclePolynomial a b t).re| := by
        rw [hrepr, linearCirclePolynomial_rotated_re hab]
      _ ≤ ‖Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * linearCirclePolynomial a b t‖ :=
        Complex.abs_re_le_norm _
      _ = _ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  unfold cosineCircleMean linearCircleMean
  apply div_le_div_of_nonneg_right _ pi_pos.le
  rw [← shifted_cosine_integral p s]
  exact intervalIntegral.integral_mono_on (by linarith [pi_pos])
    (((continuous_cosine_power hp.le).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    ((continuous_linearCirclePower hp.le a b).intervalIntegrable _ _) (fun t _ => hpoint t)

private theorem linearCirclePolynomial_half_norm (t : ℝ) :
    ‖linearCirclePolynomial (1 / 2) (1 / 2) t‖ = |cos t| := by
  have h :
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) *
        linearCirclePolynomial (1 / 2) (1 / 2) t = (cos t : ℂ) := by
    rw [rotated_linear]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg, Complex.ofReal_re]
      norm_num; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg, Complex.ofReal_im]
      norm_num
  simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs] using congrArg norm h

/-- The normalized polynomial ((1+z)/2) attains the exact mean. -/
theorem linearCircleMean_half (p : ℝ) :
    linearCircleMean p (1 / 2) (1 / 2) = cosineCircleMean p := by
  simp only [linearCircleMean, cosineCircleMean, linearCirclePolynomial_half_norm]

theorem cosineCircleMean_pos {p : ℝ} (hp : 0 < p) : 0 < cosineCircleMean p := by
  apply div_pos _ pi_pos
  apply intervalIntegral.integral_pos (by linarith [pi_pos])
    (continuous_cosine_power hp.le).continuousOn
    (fun t _ => Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨0, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, by simp⟩


private theorem shifted_linearCirclePower_integral (p : ℝ) (a b : ℂ) (s : ℝ) :
    (∫ t in -(π / 2)..π / 2, ‖linearCirclePolynomial a b (t + s)‖ ^ p) =
      ∫ t in -(π / 2)..π / 2, ‖linearCirclePolynomial a b t‖ ^ p := by
  let f : ℝ → ℝ := fun t => ‖linearCirclePolynomial a b t‖ ^ p
  have periodic : Function.Periodic f π := by
    intro t
    have hphase : Complex.exp (((2 * t + 2 * π : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) := by
      push_cast
      exact Complex.exp_mul_I_periodic (2 * (t : ℂ))
    change ‖linearCirclePolynomial a b (t + π)‖ ^ p = ‖linearCirclePolynomial a b t‖ ^ p
    rw [linearCirclePolynomial, linearCirclePolynomial, mul_add, hphase]
  change (∫ t in -(π / 2)..π / 2, f (t + s)) = ∫ t in -(π / 2)..π / 2, f t
  rw [intervalIntegral.integral_comp_add_right]
  have hi := periodic.intervalIntegral_add_eq (-(π / 2) + s) (-(π / 2))
  convert hi using 2 <;> ring

private theorem linearCircleMean_nonneg (p : ℝ) (a b : ℂ) :
    0 ≤ linearCircleMean p a b :=
  div_nonneg (intervalIntegral.integral_nonneg_of_forall (by linarith [pi_pos])
    (fun t => Real.rpow_nonneg (norm_nonneg _) _)) pi_pos.le

/-- The probability arclength mean bounds the value at every point of the circle. -/
theorem linearCircleMean_eval_bound {p : ℝ} (hp : 0 < p) (a b : ℂ) (s : ℝ) :
    cosineCircleMean p * ‖linearCirclePolynomial a b s‖ ^ p ≤ linearCircleMean p a b := by
  let E (t : ℝ) := Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)
  let W := linearCirclePolynomial a b s
  by_cases hW : W = 0
  · change cosineCircleMean p * ‖W‖ ^ p ≤ linearCircleMean p a b
    simpa [hW, Real.zero_rpow hp.ne'] using linearCircleMean_nonneg p a b
  let a' := a / W
  let b' := b * E s / W
  have hnorm : a' + b' = 1 := by
    dsimp [a', b']
    rw [← add_div]
    change W / W = 1
    exact div_self hW
  have hpoint (t : ℝ) :
      linearCirclePolynomial a' b' t = linearCirclePolynomial a b (t + s) / W := by
    have hE : E (t + s) = E t * E s := by
      dsimp [E]
      push_cast
      rw [← Complex.exp_add]
      ring_nf
    change a' + b' * E t = (a + b * E (t + s)) / W
    rw [hE]
    dsimp [a', b']
    ring
  have hmean : linearCircleMean p a' b' = linearCircleMean p a b / (‖W‖ ^ p) := by
    unfold linearCircleMean
    simp_rw [hpoint, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [intervalIntegral.integral_div, shifted_linearCirclePower_integral]
    ring
  have h := linearCircleMean_lower hp hnorm
  rw [hmean] at h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hW) _)).mp h

/-- The supremum of the (p)-th powers of the absolute values on the circle. -/
def linearCircleSupPower (p : ℝ) (a b : ℂ) : ℝ :=
  ⨆ t : ℝ, ‖linearCirclePolynomial a b t‖ ^ p

/-- The sharp ratio of the supremum (p)-th power and the probability mean
for nonzero polynomials of degree at most one. -/
def linearCircleConstant (p : ℝ) : ℝ :=
  sSup {K : ℝ | ∃ (a b : ℂ), (a ≠ 0 ∨ b ≠ 0) ∧
    K = linearCircleSupPower p a b / linearCircleMean p a b}

/-- Extremality for the actual sharp circle evaluation constant. -/
theorem linearCircleConstant_eq_inv_mean {p : ℝ} (hp : 0 < p) :
    linearCircleConstant p = (cosineCircleMean p)⁻¹ := by
  have hcospos := cosineCircleMean_pos hp
  have hpoint (a b : ℂ) (t : ℝ) :
      ‖linearCirclePolynomial a b t‖ ^ p ≤ linearCircleMean p a b / cosineCircleMean p :=
    (le_div_iff₀ hcospos).mpr (by
      rw [mul_comm]
      exact linearCircleMean_eval_bound hp a b t)
  have hsup (a b : ℂ) : linearCircleSupPower p a b ≤
      linearCircleMean p a b / cosineCircleMean p := ciSup_le (hpoint a b)
  have hhalf : linearCircleSupPower p (1 / 2) (1 / 2) = 1 := by
    apply le_antisymm
    · simpa only [linearCircleMean_half, div_self hcospos.ne'] using hsup (1 / 2) (1 / 2)
    · have hbdd : BddAbove (Set.range (fun t : ℝ =>
          ‖linearCirclePolynomial (1 / 2) (1 / 2) t‖ ^ p)) := ⟨_, by
        rintro _ ⟨t, rfl⟩
        exact hpoint (1 / 2) (1 / 2) t⟩
      simpa only [linearCircleSupPower, linearCirclePolynomial_half_norm, cos_zero, abs_one, one_rpow] using
        le_ciSup hbdd 0
  have hl : ∃ (a b : ℂ), (a ≠ 0 ∨ b ≠ 0) ∧
      (cosineCircleMean p)⁻¹ = linearCircleSupPower p a b / linearCircleMean p a b := by
    refine ⟨1 / 2, 1 / 2, Or.inl (by norm_num), ?_⟩
    rw [hhalf, linearCircleMean_half, one_div]
  have hu (a b : ℂ) :
      linearCircleSupPower p a b / linearCircleMean p a b ≤ (cosineCircleMean p)⁻¹ := by
    have hM := linearCircleMean_nonneg p a b
    rcases hM.eq_or_lt with heq | hpos
    · rw [← heq, div_zero]
      exact inv_nonneg.mpr hcospos.le
    · rw [div_le_iff₀ hpos, inv_mul_eq_div]
      exact hsup a b
  apply le_antisymm
  · apply csSup_le ⟨_, hl⟩
    rintro x ⟨a, b, _, rfl⟩
    exact hu a b
  · apply le_csSup _ hl
    refine ⟨(cosineCircleMean p)⁻¹, ?_⟩
    rintro x ⟨a, b, _, rfl⟩
    exact hu a b

end R552
