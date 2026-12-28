module

public import R552.Disk
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The degree-one, `p = 2` circle calculation from Section 7.

The Haar measure used by `AddCircle` is normalized.  Thus the equality below
is an equality for the probability arclength mean in the manuscript, not a
finite-dimensional surrogate.
-/

noncomputable section

open scoped ComplexConjugate ENNReal
open MeasureTheory

namespace R552

variable (T : ℝ) [Fact (0 < T)]

/-- Value at the distinguished point `1` of a degree-one circle polynomial. -/
def degreeOneValue (a : Fin 2 → ℂ) : ℂ := a 0 + a 1

/-- Coefficients of the normalized degree-one extremizer `(1 + z)/2`. -/
def degreeOneExtremizer : Fin 2 → ℂ := fun _ => (1 / 2 : ℂ)

theorem degreeOne_energy_lower (a : Fin 2 → ℂ)
    (ha : degreeOneValue a = 1) :
    (1 / 2 : ℝ) ≤ coefficientEnergy a := by
  have hre : (a 0).re + (a 1).re = 1 := by
    have h := congrArg Complex.re ha
    simpa [degreeOneValue] using h
  have him : (a 0).im + (a 1).im = 0 := by
    have h := congrArg Complex.im ha
    simpa [degreeOneValue] using h
  rw [coefficientEnergy, Fin.sum_univ_two,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  nlinarith [sq_nonneg ((a 0).re - (a 1).re),
    sq_nonneg ((a 0).im - (a 1).im)]

theorem degreeOne_circle_energy_lower (a : Fin 2 → ℂ)
    (ha : degreeOneValue a = 1) :
    (1 / 2 : ℝ) ≤ ‖circlePolynomial (T := T) 1 a‖ ^ 2 := by
  rw [circlePolynomial_parseval]
  exact degreeOne_energy_lower a ha

theorem degreeOneExtremizer_value : degreeOneValue degreeOneExtremizer = 1 := by
  norm_num [degreeOneValue, degreeOneExtremizer]

theorem degreeOneExtremizer_energy :
    coefficientEnergy degreeOneExtremizer = (1 / 2 : ℝ) := by
  norm_num [coefficientEnergy, degreeOneExtremizer]

/-- The normalized circle mean of `|(1+z)/2|²` is exactly `1/2`. -/
theorem degreeOneExtremizer_circle_energy :
    ‖circlePolynomial (T := T) 1 degreeOneExtremizer‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [circlePolynomial_parseval]
  exact degreeOneExtremizer_energy

/-- Exact sharp degree-one evaluation statement at exponent two. -/
theorem degreeOne_pTwo_sharp (a : Fin 2 → ℂ)
    (ha : degreeOneValue a = 1) :
    (1 / 2 : ℝ) ≤ ‖circlePolynomial (T := T) 1 a‖ ^ 2 ∧
      ‖circlePolynomial (T := T) 1 degreeOneExtremizer‖ ^ 2 = (1 / 2 : ℝ) :=
  ⟨degreeOne_circle_energy_lower (T := T) a ha,
    degreeOneExtremizer_circle_energy (T := T)⟩

end R552
