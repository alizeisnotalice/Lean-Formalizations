module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace R533

open Complex Real

/-- The consecutive-frequency polynomial used for the sharp lower witness
in the `0123` Sidon-constant calculation. -/
def consecutivePolynomial (z : ℂ) : ℂ := -4 + 6 * z + 3 * z ^ 2 + 2 * z ^ 3

/-- On the unit circle the squared modulus of the consecutive witness is
the elementary trigonometric polynomial `65 - 16 Re(z³)`. -/
theorem consecutivePolynomial_normSq (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (consecutivePolynomial z) = 65 - 16 * (z ^ 3).re := by
  change z.re * z.re + z.im * z.im = 1 at hz
  simp [consecutivePolynomial, pow_succ, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  linear_combination
    (4 * z.re ^ 4 + 12 * z.re ^ 3 + 8 * z.re ^ 2 * z.im ^ 2 + 37 * z.re ^ 2 +
      12 * z.re * z.im ^ 2 + 48 * z.re + 4 * z.im ^ 4 - 11 * z.im ^ 2 + 49) * hz

/-- The witness has sup norm at most nine on the unit circle. -/
theorem consecutivePolynomial_norm_le_nine (z : ℂ) (hz : Complex.normSq z = 1) :
    ‖consecutivePolynomial z‖ ≤ 9 := by
  have hzNorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, hz]
    norm_num
  have hzPow : ‖z ^ 3‖ = 1 := by simp [hzNorm]
  have hRe : -1 ≤ (z ^ 3).re := by
    have h := abs_re_le_norm (z ^ 3)
    rw [hzPow] at h
    exact (abs_le.mp h).1
  have hsq : ‖consecutivePolynomial z‖ ^ 2 ≤ 9 ^ 2 := by
    rw [Complex.sq_norm, consecutivePolynomial_normSq z hz]
    nlinarith
  nlinarith [norm_nonneg (consecutivePolynomial z)]

/-- The bound nine is attained, so the displayed polynomial is an exact
sup-norm certificate rather than only an upper estimate. -/
theorem consecutivePolynomial_attains_nine :
    Complex.normSq (-1 : ℂ) = 1 ∧
      ‖consecutivePolynomial (-1 : ℂ)‖ = 9 := by
  norm_num [consecutivePolynomial]

/-- A compact form of the complete `0123` witness calculation. -/
theorem consecutiveWitness_certificate :
    (∀ z : ℂ, Complex.normSq z = 1 → ‖consecutivePolynomial z‖ ≤ 9) ∧
      ∃ z : ℂ, Complex.normSq z = 1 ∧ ‖consecutivePolynomial z‖ = 9 := by
  refine ⟨consecutivePolynomial_norm_le_nine, ?_⟩
  exact ⟨-1, consecutivePolynomial_attains_nine⟩

end R533
