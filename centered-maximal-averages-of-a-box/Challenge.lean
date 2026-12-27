module

public import Mathlib

@[expose] public section

/-!
# Centered Maximal Averages of a Box

Peng, Tang and Zheng, Hexagon 2612.07597v1. Coordinates carry product
Lebesgue measure. A single function of a real parameter determines all
averaging half-widths at all spatial points.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PTZ.R363

/-- Cartesian coordinates on ℝᵈ, equipped with product Lebesgue measure. -/
abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- Closed axis-parallel box of half-widths s centered at x. -/
def box (s x : Space d) : Set (Space d) := {y | ∀ i, |y i - x i| ≤ s i}

/-- Positivity of every half-width of the input box. -/
def Positive (s : Space d) : Prop := ∀ i, 0 < s i

/-- Positive, coordinatewise nondecreasing, locally absolutely continuous radii,
at least one of which grows to infinity at the right end. -/
def Admissible (r : ℝ → Space d) : Prop :=
  (∀ l, Positive (r l)) ∧
  (∀ i, Monotone (fun l => r l i)) ∧
  (∀ (i : Fin d) (a b : ℝ), AbsolutelyContinuousOnInterval (fun l => r l i) a b) ∧
  ∃ i, Tendsto (fun l => r l i) atTop atTop

/-- Every coordinate shrinks to zero at the left end. -/
def Shrinks (r : ℝ → Space d) : Prop := ∀ i, Tendsto (fun l => r l i) atBot (𝓝 0)

/-- A_l(x), the volume of the intersection divided by the full averaging volume. -/
def average (s : Space d) (r : ℝ → Space d) (l : ℝ) (x : Space d) : ℝ≥0∞ :=
  volume (box s 0 ∩ box (r l) x) / volume (box (r l) 0)

/-- Centered maximal function of the given box indicator along the prescribed chain. -/
def maximal (s : Space d) (r : ℝ → Space d) (x : Space d) : ℝ≥0∞ :=
  ⨆ l : ℝ, average s r l x

/-- The strict superlevel volume multiplied by its level. -/
def weakMass (s : Space d) (r : ℝ → Space d) (lam : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal lam * volume {x | ENNReal.ofReal lam < maximal s r x}

/-- Theorem 1.1, weak (1,1) with constant one at every positive level. -/
theorem theorem_1_1_upper (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (lam : ℝ) (hl : 0 < lam) :
    weakMass s r lam ≤ volume (box s 0) := by
  sorry

/-- Theorem 1.1, exact weak norm if the averaging rectangles shrink at the left end. -/
theorem theorem_1_1_sharp (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (hzero : Shrinks r) :
    (⨆ (lam : ℝ) (_ : 0 < lam), weakMass s r lam) = volume (box s 0) := by
  sorry

/-- The cube family r_i(l) = exp(l), independent of the spatial point. -/
def cubes (d : ℕ) (l : ℝ) : Space d := fun _ => Real.exp l

/-- The centered cube consequence for an arbitrary positive-dimensional input box. -/
theorem cube_case (hd : 0 < d) (s : Space d) (hs : Positive s) :
    (⨆ (lam : ℝ) (_ : 0 < lam), weakMass s (cubes d) lam) = volume (box s 0) := by
  sorry

/-- The measure P_l with density A_l/|Q| relative to product Lebesgue measure. -/
def spatialLaw (s : Space d) (r : ℝ → Space d) (l : ℝ) : Measure (Space d) :=
  (volume : Measure (Space d)).withDensity (fun x => average s r l x / volume (box s 0))

/-- The logarithmic loss T_l, taking value +∞ at zero overlap. -/
def loss (s : Space d) (r : ℝ → Space d) (l : ℝ) (x : Space d) : ℝ≥0∞ :=
  let a := average s r l x
  if a = 0 then ∞ else ENNReal.ofReal (-Real.log a.toReal)

/-- Indices on the strictly sloping part of the one-dimensional overlap. -/
def slopes (s : Space d) (r : ℝ → Space d) (l : ℝ) (x : Space d) : Finset (Fin d) :=
  Finset.univ.filter fun i => |s i - r l i| < |x i| ∧ |x i| < s i + r l i

/-- The deterministic shift t in the one-time law (2.1). -/
def shift (s : Space d) (r : ℝ → Space d) (l : ℝ) : ℝ :=
  ∑ i : Fin d, max 0 (Real.log (r l i / s i))

/-- Probability that the sloping coordinates are exactly J in the independent Bernoulli law. -/
def activeMass (s : Space d) (r : ℝ → Space d) (l : ℝ) (J : Finset (Fin d)) : ℝ≥0∞ :=
  ∏ i : Fin d, ENNReal.ofReal
    (let p := min (s i) (r l i) / max (s i) (r l i)
     if i ∈ J then p else 1 - p)

/-- Exponential distribution of rate two on the real line. -/
def exponential : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun u => if 0 ≤ u then ENNReal.ofReal (2 * Real.exp (-2 * u)) else 0)

/-- Equation (2.1), joint distribution of T and the complete set of sloping indices.
The product measure supplies independent rate-two exponentials. -/
theorem fixed_time_law (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (l : ℝ) (J : Finset (Fin d)) (E : Set ℝ≥0∞) (hE : MeasurableSet E) :
    spatialLaw s r l {x | slopes s r l x = J ∧ loss s r l x ∈ E} =
      activeMass s r l J * (Measure.pi (fun _ : Fin d => exponential))
        {z : Space d | ENNReal.ofReal (shift s r l + ∑ i ∈ J, z i) ∈ E} := by
  sorry

/-- The logarithmic derivative a_i(l), zero where the derivative does not exist. -/
def rate (r : ℝ → Space d) (l : ℝ) (i : Fin d) : ℝ :=
  deriv (fun u => Real.log (r u i)) l

/-- V_l(x), adding a_i B_i/2 below s_i and a_i(1−B_i/2) at or above s_i. -/
def speed (s : Space d) (r : ℝ → Space d) (l : ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d,
    let b : ℝ := if i ∈ slopes s r l x then 1 else 0
    if r l i < s i then rate r l i * b / 2 else rate r l i * (1 - b / 2)

/-- Extend a test on nonnegative reals to +∞ by the value zero. -/
def test (g : ℝ → ℝ≥0∞) (v : ℝ≥0∞) : ℝ≥0∞ := if v = ∞ then 0 else g v.toReal

/-- The occupation integral of Lemma 3.1, with no finiteness restriction on the test. -/
def occupation (s : Space d) (r : ℝ → Space d) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ l : ℝ, (∫⁻ x, ENNReal.ofReal (speed s r l x) * test g (loss s r l x)
    ∂(spatialLaw s r l)) ∂volume

/-- Normalization and the zero mass of infinite losses in Lemma 3.1. -/
theorem lemma_3_1_probability (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (l : ℝ) :
    IsProbabilityMeasure (spatialLaw s r l) ∧ spatialLaw s r l {x | loss s r l x = ∞} = 0 := by
  sorry

/-- Lemma 3.1 for every nonnegative Borel test, including equality in the shrinking case.
The values of g on negative reals do not enter either side. -/
theorem lemma_3_1_occupation (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    occupation s r g ≤ (∫⁻ u in Set.Ici (0 : ℝ), g u ∂volume) ∧
    (Shrinks r → occupation s r g = (∫⁻ u in Set.Ici (0 : ℝ), g u ∂volume)) := by
  sorry

/-- Equation (4.1), at each fixed x and almost every parameter in the positive range.
The derivative is only bounded above. -/
theorem loss_derivative (s : Space d) (r : ℝ → Space d) (hs : Positive s)
    (hr : Admissible r) (x : Space d) :
    ∀ᵐ l ∂(volume : Measure ℝ), 0 < average s r l x →
      DifferentiableAt ℝ (fun u => (loss s r u x).toReal) l ∧
      deriv (fun u => (loss s r u x).toReal) l ≤ speed s r l x := by
  sorry

end PTZ.R363

end
