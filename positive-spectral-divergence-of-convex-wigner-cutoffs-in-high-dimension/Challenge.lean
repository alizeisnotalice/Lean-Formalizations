module

public import Mathlib

/-!
# Positive spectral divergence of convex Wigner cutoffs in high dimension

Theorem 1.1 of Peng, Tang and Zheng, Hexagon 2612.08059v1. Each clause
has its own normalized Schwartz function and signed Wigner integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace PalomarR506

/-- Configuration space with the Euclidean inner product and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Phase space in position and momentum coordinates, with product Lebesgue measure. -/
abbrev Phase (d : ℕ) := Space d × Space d

/-- The closed Euclidean ball in phase space, using both squared coordinate norms. -/
def phaseBall (d : ℕ) (r : ℝ) : Set (Phase d) :=
  {z | Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ r}

/-- The cross-Wigner distribution in the negative two-pi Fourier convention. -/
def wigner {d : ℕ} (f g : SchwartzMap (Space d) ℂ) (z : Phase d) : ℂ :=
  ∫ y : Space d, Complex.exp ((↑(-2 * Real.pi * inner ℝ y z.2) : ℂ) * Complex.I) *
    f (z.1 + (1 / 2 : ℝ) • y) * conj (g (z.1 - (1 / 2 : ℝ) • y))

/-- The signed real diagonal pairing with the Weyl symbol of the set. -/
def signedIntegral {d : ℕ} (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ) : ℝ :=
  (∫ z in E, wigner f f z).re

/-- Compact convex body with nonempty interior in the full phase space. -/
def isBody {d : ℕ} (E : Set (Phase d)) : Prop :=
  IsCompact E ∧ Convex ℝ E ∧ (interior E).Nonempty

/-- A regular real-analytic local sublevel description with positive outward
second fundamental form, tested on all nonzero tangent vectors. -/
def analyticPositiveBoundary {d : ℕ} (E : Set (Phase d)) : Prop :=
  ∀ z ∈ frontier E, ∃ φ : Phase d → ℝ,
    AnalyticAt ℝ φ z ∧ φ z = 0 ∧ fderiv ℝ φ z ≠ 0 ∧
    (∃ U : Set (Phase d), IsOpen U ∧ z ∈ U ∧ ∀ y ∈ U, (y ∈ E ↔ φ y ≤ 0)) ∧
    ∀ v : Phase d, v ≠ 0 → fderiv ℝ φ z v = 0 →
      0 < fderiv ℝ (fderiv ℝ φ) z v v

/-- The witness at radius R, with the coefficient of the radial loss left explicit. -/
def witness (d : ℕ) (R c loss : ℝ) (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ) : Prop :=
  isBody E ∧ phaseBall d (R - loss / R ^ 3) ⊆ E ∧ E ⊆ phaseBall d R ∧
    (∫ x : Space d, ‖f x‖ ^ 2) = (1 : ℝ) ∧
    c * R ^ ((d : ℝ) - 7 / 2) ≤ signedIntegral E f

/-- Theorem 1.1. Both the compact convex and the analytic positively curved
families exist at every sufficiently large real radius, with dimension-only constants. -/
theorem positiveSpectralDivergence (d : ℕ) (hd : 4 ≤ d) :
    ∃ c c' R₀ : ℝ, 0 < c ∧ 0 < c' ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (∃ (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ),
        witness d R c (1 / 10000) E f) ∧
      (∃ (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ),
        witness d R c' (2 / 10000) E f ∧ analyticPositiveBoundary E) := by
  sorry


/-- Section 5: the exact critical volume power, with all large radii retained. -/
theorem criticalVolumeFamily (d : ℕ) (hd : 4 ≤ d) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ),
        isBody E ∧ analyticPositiveBoundary E ∧
        phaseBall d (R - (2 / 10000 : ℝ) / R ^ 3) ⊆ E ∧ E ⊆ phaseBall d R ∧
        (∫ x : Space d, ‖f x‖ ^ 2) = (1 : ℝ) ∧
        c * (volume.real E) ^ ((2 * (d : ℝ) - 7) / (4 * d)) ≤ signedIntegral E f := by
  sorry

/-- Section 5: every smaller volume exponent fails with arbitrary positive prefactor. -/
theorem noVolumeLoss (d : ℕ) (hd : 4 ≤ d) (δ M : ℝ)
    (hδ : δ < (2 * (d : ℝ) - 7) / (4 * d)) (hM : 0 < M) :
    ∃ (E : Set (Phase d)) (f : SchwartzMap (Space d) ℂ),
      isBody E ∧ analyticPositiveBoundary E ∧
      (∫ x : Space d, ‖f x‖ ^ 2) = (1 : ℝ) ∧
      M * (volume.real E) ^ δ < signedIntegral E f := by
  sorry

end PalomarR506
