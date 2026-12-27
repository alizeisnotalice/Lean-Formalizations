module

public import Mathlib

/-! # Sharp Constants in the Carbery–Wright Inequality

Independent statement targets for Hexagon 2612.07286v3.
The parameter n = 0 denotes the log-concave class in all dimensions.
For n > 0 it denotes normalized convex volume in precisely dimension n. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PalomarR193

/-- Real coordinates for the domain of a polynomial. -/
abbrev Domain (d : ℕ) := Fin d → ℝ

/-- The Minkowski convex combination of two sets. -/
def mix {d : ℕ} (A B : Set (Domain d)) (s : ℝ) : Set (Domain d) :=
  {z | ∃ x ∈ A, ∃ y ∈ B, z = (1 - s) • x + s • y}

/-- Log-concavity of a probability, tested on compact sets. Singular laws are allowed. -/
def logConcave {d : ℕ} (μ : Measure (Domain d)) : Prop :=
  ∀ A B : Set (Domain d), IsCompact A → IsCompact B → ∀ s : ℝ, 0 < s → s < 1 →
    (μ.real A) ^ (1 - s) * (μ.real B) ^ s ≤ μ.real (mix A B s)

/-- The two classes of probability laws from Section 1. -/
def admissible (n : ℕ) {d : ℕ} (μ : Measure (Domain d)) : Prop :=
  IsProbabilityMeasure μ ∧
    if n = 0 then logConcave μ
    else d = n ∧ ∃ K : Set (Domain d), IsCompact K ∧ Convex ℝ K ∧
      (interior K).Nonempty ∧ μ = (volume K)⁻¹ • volume.restrict K

/-- Finite sums of real monomials of total degree at most k with vector coefficients. -/
def polynomial {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (P : Domain d → E) : Prop :=
  ∃ (s : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → E),
    (∀ j ∈ s, (∑ i, j i) ≤ k) ∧ ∀ x, P x = ∑ j ∈ s, (∏ i, x i ^ j i) • a j

/-- The positive-order integral mean, including the range below one. -/
def meanNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (Domain d)) (P : Domain d → E) (r : ℝ) : ℝ :=
  (∫ x, ‖P x‖ ^ r ∂μ) ^ (1 / r)

/-- A uniform estimate at the specified dimension class, degree and moment order. -/
def estimate (n k : ℕ) (r C : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Prop :=
  ∀ (d : ℕ) (μ : Measure (Domain d)), admissible n μ →
    ∀ P : Domain d → E, polynomial k P → 0 < meanNorm μ P r →
      ∀ u : ℝ, 0 < u →
        μ.real {x | ‖P x‖ ≤ u} ≤ C * (u / meanNorm μ P r) ^ (1 / (k : ℝ))

/-- The exponential or rescaled simplex moment in Section 1. -/
def modelMoment (n : ℕ) (h : ℝ) : ℝ :=
  if n = 0 then Real.Gamma (h + 1)
  else (n : ℝ) ^ h * Real.Gamma (h + 1) * Real.Gamma ((n : ℝ) + 1) /
    Real.Gamma ((n : ℝ) + h + 1)

/-- The proposed least coefficient, with the constant-polynomial branch for k = 1. -/
def sharp (n k : ℕ) (r : ℝ) : ℝ :=
  if k = 1 then max 1 (2 * (modelMoment n r) ^ (1 / r))
  else (2 : ℝ) ^ (2 - 1 / (k : ℝ)) * (modelMoment n (k * r)) ^ (1 / (k * r))

/-- Theorem 1.1. Scalar and uniform Banach-valued Carbery–Wright constants coincide. -/
theorem theorem_1_1 (n k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r) :
    IsLeast {C : ℝ | estimate n k r C ℝ} (sharp n k r) ∧
    IsLeast {C : ℝ | ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E], estimate n k r C E} (sharp n k r) := by sorry

/-- The survival function at a nonnegative argument, extended by one to negative values. -/
def survival (θ w : ℝ) : ℝ :=
  if w < 0 then 1 else if θ = 0 then Real.exp (-w)
  else (max (1 - θ * w) 0) ^ (1 / θ)

/-- The density on the interior of the positive support; endpoint values are immaterial. -/
def density (θ w : ℝ) : ℝ :=
  if 0 < w ∧ θ * w < 1 then
    if θ = 0 then Real.exp (-w) else (1 - θ * w) ^ (1 / θ - 1)
  else 0

/-- The probability measure of W for the full range 0 ≤ θ ≤ 1. -/
def law (θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun w => ENNReal.ofReal (density θ w))

/-- The common upper envelope evaluated at a realization of W. -/
def envelope (k : ℕ) (t w : ℝ) : ℝ :=
  if w ≤ t then 1 else (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (2 * w / t - 1)

/-- Lemma 2.1. Every strict upper tail is bounded by that of the common envelope. -/
theorem lemma_2_1 (n k d : ℕ) (hk : 1 ≤ k) (μ : Measure (Domain d))
    (hμ : admissible n μ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : Domain d → E) (hP : polynomial k P)
    (u : ℝ) (hu : 0 < u) (p t : ℝ) (hp : p = μ.real {x | ‖P x‖ ≤ u})
    (hp₀ : 0 < p) (hp₁ : p < 1) (ht : (law (1 / (n : ℝ))).real (Iic t) = p) :
    ∀ b : ℝ, μ.real {x | b < ‖P x‖ / u} ≤
      (law (1 / (n : ℝ))).real {w | b < envelope k t w} := by sorry

/-- The function M in Proposition 4.1. -/
def affineMoment (θ r t : ℝ) : ℝ :=
  ∫ w, ((1 - survival θ t) * (if w ≤ t then 1 else 2 * w / t - 1)) ^ r ∂(law θ)

/-- Proposition 4.1. The supremum over all interior thresholds for each real θ in [0,1]. -/
theorem proposition_4_1 (θ r : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hr : 0 < r) :
    IsLUB (affineMoment θ r '' {t : ℝ | 0 < t ∧ θ * t < 1})
      (max 1 ((2 : ℝ) ^ r * (∫ w, w ^ r ∂(law θ)))) := by sorry

end PalomarR193
