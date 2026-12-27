module

public import Mathlib

@[expose] public section

/-!
# The Critical Aperture for Poisson Maximal Functions

Peng, Tang and Zheng, Hexagon 2612.07291v2. All norms use Lebesgue measure.
The aperture sequence is indexed by the natural numbers and only positive
dimensions enter the supremum. All the suprema defining norms are extended.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace PTZ.R263

/-- Euclidean space in dimension d with its canonical Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Poisson kernel of height t at displacement z, normalized to have mass one for t > 0. -/
def kernel {d : ℕ} (t : ℝ) (z : Space d) : ℝ :=
  let h := ((d : ℝ) + 1) / 2
  Real.Gamma h / Real.pi ^ h * t / (t ^ 2 + ‖z‖ ^ 2) ^ h

/-- Poisson extension of a complex function evaluated at (y,t). -/
def poisson {d : ℕ} (f : Space d → ℂ) (t : ℝ) (y : Space d) : ℂ :=
  ∫ z : Space d, kernel t (y - z) • f z ∂volume

/-- N_α uses every positive height and the closed horizontal ball of radius αt at that height. -/
def maximal {d : ℕ} (α : ℝ) (f : Space d → ℂ) (x : Space d) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t) (y : Space d) (_ : ‖y - x‖ ≤ α * t),
    ENNReal.ofReal ‖poisson f t y‖

/-- Strong Lᵖ operator norm, taking all complex Lᵖ inputs with positive norm. -/
def operatorNorm (p : ℝ) (d : ℕ) (α : ℝ) : ℝ≥0∞ :=
  ⨆ (f : Space d → ℂ) (_ : MemLp f (ENNReal.ofReal p) volume)
    (_ : 0 < eLpNorm f (ENNReal.ofReal p) volume),
      eLpNorm (maximal α f) (ENNReal.ofReal p) volume /
        eLpNorm f (ENNReal.ofReal p) volume

/-- The scale T. At zero gap, the minimum with the infinite reciprocal is exactly √d. -/
def transitionScale (p : ℝ) (d : ℕ) (α : ℝ) : ℝ :=
  let δ := |p - 1 - α ^ 2|
  if δ = 0 then Real.sqrt d else min (Real.sqrt d) (1 / δ)

/-- Theorem 1.1, sequence criterion. The right side is strict limsup separation expressed
by an eventual uniform upper bound, valid even for unbounded sequences. -/
theorem theorem_1_1_sequence (p : ℝ) (hp : 1 < p) (α : ℕ → ℝ)
    (hα : ∀ d : ℕ, 0 < d → 0 ≤ α d) :
    (⨆ (d : ℕ) (_ : 0 < d), operatorNorm p d (α d)) < ∞ ↔
      ∃ b : ℝ, b < Real.sqrt (p - 1) ∧ ∀ᶠ d in atTop, α d ≤ b := by
  sorry

/-- Theorem 1.1, quantitative transition estimate with one pair of constants for all
positive dimensions and all nonnegative apertures on both sides of the boundary. -/
theorem theorem_1_1_transition (p : ℝ) (hp : 1 < p) :
    ∃ T₀ c : ℝ, 1 ≤ T₀ ∧ 0 < c ∧
      ∀ (d : ℕ) (α : ℝ), 0 < d → 0 ≤ α → T₀ ≤ transitionScale p d α →
        ENNReal.ofReal (c * transitionScale p d α ^ (1 / (2 * p))) ≤ operatorNorm p d α := by
  sorry

/-- Theorem 1.1, exponential lower bound at every fixed supercritical aperture. -/
theorem theorem_1_1_supercritical (p α : ℝ) (hp : 1 < p) (hα : 0 ≤ α)
    (hgap : p - 1 < α ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (Real.exp (c * d)) ≤ operatorNorm p d α := by
  sorry

/-- Fixed-aperture consequence of Theorem 1.1, including the vertical aperture zero. -/
theorem fixed_aperture (p α : ℝ) (hp : 1 < p) (hα : 0 ≤ α) :
    (⨆ (d : ℕ) (_ : 0 < d), operatorNorm p d α) < ∞ ↔ α ^ 2 < p - 1 := by
  sorry

/-- Critical case of the theorem at α = √(p−1), with growth d^(1/(4p)). -/
theorem critical_growth (p : ℝ) (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (c * (d : ℝ) ^ (1 / (4 * p))) ≤ operatorNorm p d (Real.sqrt (p - 1)) := by
  sorry

/-- The explicit dimension-free upper estimate from Section 2 for every admissible a,c
and all smaller apertures α'. The parameters a' and b denote a/(a−1) and p/a. -/
theorem subcritical_upper (p α a c : ℝ) (hp : 1 < p) (hα : 0 ≤ α)
    (ha : 1 + α ^ 2 < a) (hap : a < p) (hc : 0 < c) :
    let a' := a / (a - 1)
    let b := p / a
    let D := a' - (a' - 1) * c ^ 2 - a' * (a' - 1) * α ^ 2
    0 < D → ∀ (d : ℕ) (α' : ℝ), 0 < d → 0 ≤ α' → α' ≤ α →
      ∀ f : Space d → ℂ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (maximal α' f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal ((c ^ (1 - a') / Real.sqrt D) ^ (1 / a') *
            (2 * b / (b - 1)) ^ (1 / a)) * eLpNorm f (ENNReal.ofReal p) volume := by
  sorry

end PTZ.R263

end
