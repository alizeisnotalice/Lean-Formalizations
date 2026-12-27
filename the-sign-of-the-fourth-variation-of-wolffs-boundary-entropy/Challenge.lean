module

public import Mathlib

@[expose] public section

namespace PalomarQ25

open Filter MeasureTheory
open scoped ContDiff Topology

/-- Horizontal space, with ambient dimension n = m + 1. -/
abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m : ℕ}

/-- The real test functions in the paper. -/
def Test (f : Space m → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- Upper half-space Poisson extension with the prescribed trace at height zero. -/
noncomputable def poisson (f : Space m → ℝ) (x : Space m) (t : ℝ) : ℝ :=
  if 0 < t then
    let s : ℝ := ((m : ℝ) + 1) / 2
    (Real.Gamma s / Real.pi ^ s) *
      ∫ y : Space m, t * f y / (‖x - y‖ ^ 2 + t ^ 2) ^ s
  else f x

/-- The upward boundary derivative U, with the positive t direction pointing inward. -/
noncomputable def upward (f : Space m → ℝ) (x : Space m) : ℝ :=
  derivWithin (poisson f x) (Set.Ici 0) 0

/-- The positive square root of the negative horizontal Laplacian, Λ = -U. -/
noncomputable def halfLaplacian (f : Space m → ℝ) (x : Space m) : ℝ :=
  -upward f x

/-- Integrand of the third variation C in (1). -/
noncomputable def cubicDensity (f : Space m → ℝ) (x : Space m) : ℝ :=
  (upward f x) ^ 3 - 3 * ‖gradient f x‖ ^ 2 * upward f x

/-- The fourth derivative density on p. 2, before the divergence subtraction. -/
noncomputable def fourthDensity (f : Space m → ℝ) (x : Space m) : ℝ :=
  let a := halfLaplacian f
  let A := (a x) ^ 2
  let S := ‖gradient f x‖ ^ 2
  12 * f x * S * (Laplacian.laplacian f x) +
    24 * f x * a x * inner ℝ (gradient f x) (gradient a x) +
    12 * (S - A) * halfLaplacian (fun y => f y * a y) x +
    2 * A ^ 2 + 12 * S * A + 6 * S ^ 2

/-- The coefficient Q of the fourth power of the deformation parameter. -/
noncomputable def quartic (f : Space m → ℝ) : ℝ :=
  (∫ x : Space m, fourthDensity f x) / 24

/-- The functional L_f(θ) in (3), with the sign convention of (2). -/
noncomputable def feedback (f θ : Space m → ℝ) : ℝ :=
  12 * ∫ x : Space m,
    (upward θ x * (‖gradient f x‖ ^ 2 - (upward f x) ^ 2) +
      2 * upward f x * inner ℝ (gradient f x) (gradient θ x))

/-- The dilation θ_R, used at positive R. -/
noncomputable def quadraticTest (φ : Space m → ℝ) (R : ℝ) (x : Space m) : ℝ :=
  R ^ 2 * φ (R⁻¹ • x)

/-- The value on the right side of the limit in Theorem 2. -/
noncomputable def feedbackLimit (f : Space m → ℝ) : ℝ :=
  12 * ((m : ℝ) - 1) * (∫ x : Space m, f x * halfLaplacian f x)

/-- Theorem 1, p. 1. The integral in (1) converges absolutely and vanishes. -/
theorem negative_fourth_variation (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : Space m → ℝ, Test f ∧ f ≠ 0 ∧ (∀ x, f (-x) = -f x) ∧
      Integrable (cubicDensity f) ∧ (∫ x : Space m, cubicDensity f x) = 0 ∧
      quartic f < 0 := by
  sorry

/-- Theorem 2, p. 1, including its final existence assertion. -/
theorem positive_quadratic_feedback (m : ℕ) (hm : 2 ≤ m)
    (f : Space m → ℝ) (hf : Test f) (hne : f ≠ 0) :
    (∀ φ : Space m → ℝ, Test φ →
      (∀ x y : Space m, ‖x‖ = ‖y‖ → φ x = φ y) →
      (∀ x : Space m, ‖x‖ ≤ 1 → φ x = ‖x‖ ^ 2 / 2) →
      Tendsto (fun R : ℝ => feedback f (quadraticTest φ R)) atTop (𝓝 (feedbackLimit f))) ∧
    0 < feedbackLimit f ∧
    ∃ θ : Space m → ℝ, Test θ ∧ 0 < feedback f θ := by
  sorry

end PalomarQ25
