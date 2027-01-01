module

public import YauGap.Definitions
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Stationary probability stresses and their common test domain -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology

namespace YauGap

/-- Ambient space of the round sphere of dimension n+1. -/
abbrev Amb (n : ℕ) := E (n + 2)

/-- Endomorphisms of the ambient Euclidean space. -/
abbrev End (n : ℕ) := Amb n →L[ℝ] Amb n

variable {n : ℕ}

/-- An endomorphism on the tangent plane is extended by zero in the radial direction. -/
def Admissible (x : Amb n) (T : End n) : Prop :=
  T x = 0 ∧ (∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) ∧
  (∀ u, 0 ≤ ⟪T u, u⟫_ℝ) ∧ (∀ u, ⟪T u, u⟫_ℝ ≤ ‖u‖ ^ 2) ∧
  LinearMap.trace ℝ (Amb n) T.toLinearMap = (n : ℝ)

/-- The contraction with the tangential covariant derivative. Both normal slots
drop out because the extended stress is symmetric and annihilates the radius. -/
def stressDivTest (A : Amb n → End n) (Y : Amb n → Amb n) (x : Amb n) : ℝ :=
  LinearMap.trace ℝ (Amb n) ((A x).comp (fderiv ℝ Y x)).toLinearMap

/-- A Borel probability supported on the radius-√n sphere, with a measurable
stationary stress. The order and trace are relative to that very probability. -/
def IsStress (τ : Measure (Amb n)) (A : Amb n → End n) : Prop :=
  IsProbabilityMeasure τ ∧ (∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) ∧
  AEStronglyMeasurable A τ ∧ (∀ᵐ x ∂τ, Admissible x (A x)) ∧
  ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
    (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0) →
    ∫ x, stressDivTest A Y x ∂τ = 0

/-- Energy of one ambient test, with no choice of independent traces on sheets. -/
def energy (τ : Measure (Amb n)) (A : Amb n → End n) (v : Amb n → ℝ) : ℝ :=
  ∫ x, ⟪A x (gradient v x), gradient v x⟫_ℝ ∂τ

/-- Squared mass. -/
def massSq {X : Type} [MeasurableSpace X] (τ : Measure X) (v : X → ℝ) : ℝ :=
  ∫ x, (v x) ^ 2 ∂τ

/-- One global mean, also on intersecting sheets. -/
def variance {X : Type} [MeasurableSpace X] (τ : Measure X) (v : X → ℝ) : ℝ :=
  ∫ x, (v x - ∫ y, v y ∂τ) ^ 2 ∂τ

/-- Representatives of the mass-and-energy completion. The squared distance
uses the sum of the two quadratic forms on the difference of the tests. -/
def TestCauchy (τ : Measure (Amb n)) (A : Amb n → End n) (v : ℕ → Amb n → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (v i)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
    massSq τ (v i - v j) + energy τ A (v i - v j) < ε

/-- Smooth inequality with the same absolute parameter across all dimensions. -/
def SmoothBound (c : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (τ : Measure (Amb n)) (A : Amb n → End n),
    IsStress τ A → ∀ v : Amb n → ℝ, ContDiff ℝ ∞ v →
      (1 / 2 + c) * variance τ v ≤ energy τ A v

/-- Both limits exist on every representative. No extra limit assumption is made. -/
def CompletedBound (c : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (τ : Measure (Amb n)) (A : Amb n → End n),
    IsStress τ A → ∀ v : ℕ → Amb n → ℝ, TestCauchy τ A v →
      ∃ V Q : ℝ, Tendsto (fun i => variance τ (v i)) atTop (𝓝 V) ∧
        Tendsto (fun i => energy τ A (v i)) atTop (𝓝 Q) ∧ (1 / 2 + c) * V ≤ Q

end YauGap
