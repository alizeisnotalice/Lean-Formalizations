module

public import Mathlib

/-!
# Endpoint bounds for regular polygon multipliers

The three numbered statements of Peng, Tang and Zheng, Hexagon 2612.07290v2.
The inverse Fourier phase is +2πi x·ξ. Multipliers are bounded extensions
from Schwartz functions to the whole space at the specified exponent.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal ContDiff

namespace PalomarR210

/-- The Euclidean plane with its canonical volume. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Complex Lᵖ on the plane. -/
abbrev LP (p : ℝ≥0∞) := Lp ℂ p (volume : Measure Plane)

/-- Complex linear maps at a fixed exponent. Boundedness is imposed in realizes. -/
abbrev Operator (p : ℝ≥0∞) := LP p →ₗ[ℂ] LP p

/-- A bounded operator with the prescribed Fourier symbol on Schwartz data. -/
def realizes (p : ℝ≥0∞) (m : Plane → ℂ) (T : Operator p) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ f : LP p, ‖T f‖ ≤ B * ‖f‖) ∧
  ∀ f : SchwartzMap Plane ℂ, ∀ᵐ x : Plane ∂volume,
    T (f.toLp p volume) x = (𝓕⁻ (fun ξ : Plane => m ξ * (𝓕 f) ξ)) x

/-- The exact operator norm of a bounded Fourier multiplier at exponent p. -/
def hasNorm (p : ℝ≥0∞) (m : Plane → ℂ) (r : ℝ) : Prop :=
  ∃ T : Operator p, realizes p m T ∧
    IsLeast {b : ℝ | 0 ≤ b ∧ ∀ f : LP p, ‖T f‖ ≤ b * ‖f‖} r

/-- The outward unit normal at angle θ. -/
def normal (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- The positively oriented tangent at angle θ. -/
def tangent (θ : ℝ) : Plane := !₂[-Real.sin θ, Real.cos θ]

/-- A regular inscribed polygon, allowing arbitrary rotations of the first vertex. -/
def polygon (N : ℕ) (α : ℝ) : Set Plane :=
  convexHull ℝ (Set.range (fun j : Fin N =>
    normal (α + 2 * Real.pi * (j.val : ℝ) / (N : ℝ))))

/-- The sharp polygon symbol with value one on the closed polygon. -/
def polygonSymbol (N : ℕ) (α : ℝ) : Plane → ℂ :=
  (polygon N α).indicator (fun _ => (1 : ℂ))

/-- The logarithmic factor log(2+M). -/
def logFactor (M : ℕ) : ℝ := Real.log (2 + (M : ℝ))

/-- Theorem 1.1. The two strong endpoint norms coincide and have logarithmic
growth with constants independent of the side count and rotation. -/
theorem polygonEndpoints :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ α : ℝ, ∃ r : ℝ,
      c * logFactor N ≤ r ∧ hasNorm 4 (polygonSymbol N α) r ∧
      hasNorm (4 / 3) (polygonSymbol N α) r ∧ r ≤ C * logFactor N := by
  sorry

/-- A real even smooth compactly supported one-dimensional cutoff. -/
def isCutoff (β : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ ∀ s : ℝ, β (-s) = β s

/-- The localized symbol B, optionally followed by the normal Hilbert transform. -/
def localized (β γ : ℝ → ℝ) (a b θ : ℝ) (hilbert : Bool) (ξ : Plane) : ℂ :=
  let B := β (inner ℝ (tangent θ) ξ / a) * γ (inner ℝ (normal θ) ξ / b)
  if hilbert then -Complex.I * (Real.sign (inner ℝ (normal θ) ξ) : ℂ) * (B : ℂ)
  else (B : ℂ)

/-- Translation zθ(u,v), with tangential and normal widths a and b. -/
def shift (a b θ u v : ℝ) : Plane :=
  (u / a) • tangent θ + (v / b) • normal θ

/-- The positive anisotropic convolution kernel P at angle θ. -/
def weight (a b θ : ℝ) (z : Plane) : ℝ :=
  a * b / (1 + a * |inner ℝ z (tangent θ)| + b * |inner ℝ z (normal θ)|) ^ 6

/-- Extended L² norm of a finite pointwise maximum of nonnegative functions. -/
def maxNorm {M : ℕ} (F : Fin M → Plane → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x : Plane, (⨆ j : Fin M, F j x) ^ 2) ^ (1 / 2 : ℝ)

/-- The positive convolution of P with the modulus of a function, allowing infinity. -/
def smoothed (a b θ : ℝ) (f : LP 2) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ z : Plane, ENNReal.ofReal (weight a b θ z * ‖f (x - z)‖)

/-- Lemma 2.1. Both translated and smoothed maximal estimates hold for either
choice of localized operator with a constant depending only on the cutoffs. -/
theorem localizedMaximal (β γ : ℝ → ℝ) (hβ : isCutoff β) (hγ : isCutoff γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 < a → 0 < b → ∀ M : ℕ, 1 ≤ M →
      ∀ (θ : Fin M → ℝ) (hilbert : Bool), ∃ S : Fin M → Operator 2,
        (∀ j, realizes 2 (localized β γ a b (θ j) hilbert) (S j)) ∧
        ∀ h : LP 2,
          (∀ u v : ℝ,
            maxNorm (fun j x => ENNReal.ofReal ‖S j h (x - shift a b (θ j) u v)‖) ≤
              ENNReal.ofReal (C * (1 + |u| + |v|) * logFactor M * ‖h‖)) ∧
          maxNorm (fun j => smoothed a b (θ j) (S j h)) ≤
            ENNReal.ofReal (C * logFactor M * ‖h‖) := by
  sorry

/-- Smooth symbol supported in the given rectangle, with inverse Fourier
kernel bounded by C₁ times P. -/
def admissible (C₀ C₁ a b θ : ℝ) (c : Plane) (A : Plane → ℂ) : Prop :=
  ContDiff ℝ ∞ A ∧
  (∀ ξ : Plane, A ξ ≠ 0 →
    |inner ℝ (ξ - c) (tangent θ)| ≤ C₀ * a ∧
    |inner ℝ (ξ - c) (normal θ)| ≤ C₀ * b) ∧
  ∀ z : Plane, ‖(𝓕⁻ A) z‖ ≤ C₁ * weight a b θ z

/-- The symbol of the composition of A with the closed half-space projection. -/
def cut (θ : ℝ) (c : Plane) (A : Plane → ℂ) (ξ : Plane) : ℂ :=
  if inner ℝ (ξ - c) (normal θ) ≤ 0 then A ξ else 0

/-- The L⁴ norm of the Euclidean square function of a finite family. -/
def squareNorm {M : ℕ} (X : Fin M → LP 4) : ℝ≥0∞ :=
  eLpNorm (fun x : Plane => Real.sqrt (∑ j, ‖X j x‖ ^ 2)) 4 volume

/-- Proposition 3.1. The half-space cuts obey the L⁴ square estimate with
uniformity in the angles, centers, widths, admissible symbols and inputs. -/
theorem halfSpaceSquare (C₀ C₁ : ℝ) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 < a → 0 < b → ∀ M : ℕ, 1 ≤ M →
      ∀ (θ : Fin M → ℝ) (c : Fin M → Plane) (A : Fin M → Plane → ℂ),
        (∀ j, admissible C₀ C₁ a b (θ j) (c j) (A j)) →
        ∃ T : Fin M → Operator 4,
          (∀ j, realizes 4 (cut (θ j) (c j) (A j)) (T j)) ∧
          ∀ X : Fin M → LP 4, squareNorm (fun j => T j (X j)) ≤
            ENNReal.ofReal (C * logFactor M) * squareNorm X := by
  sorry

end PalomarR210
