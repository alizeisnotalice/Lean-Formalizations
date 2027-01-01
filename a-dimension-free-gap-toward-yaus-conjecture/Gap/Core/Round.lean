module

public import Gap.Core.Stress
public import YauGap.Rotation.ExponentialSphereHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Round geometry in radius-√n coordinates -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap

/-- Unit direction, scaled to the sphere of Ricci curvature one. -/
def radial (n : ℕ) (x : sphere (0 : Amb n) 1) : Amb n := Real.sqrt n • x.val

/-- Probability area, obtained by dilation of the angular part of Euclidean volume. -/
def round (n : ℕ) : Measure (Amb n) :=
  (Rotation.sphericalProbability (Amb n)).map (radial n)

variable {n : ℕ}

theorem continuous_radial (n : ℕ) : Continuous (radial n) :=
  by unfold radial; fun_prop

instance round_probability (n : ℕ) : IsProbabilityMeasure (round n) :=
  by constructor; rw [round, Measure.map_apply (continuous_radial n).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem norm_radial (x : sphere (0 : Amb n) 1) : ‖radial n x‖ = Real.sqrt n := by
  have hx : ‖x.val‖ = 1 := by simp
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hx, mul_one]

theorem round_support (n : ℕ) : ∀ᵐ x ∂round n, ‖x‖ = Real.sqrt n := by
  rw [round, ae_map_iff (continuous_radial n).measurable.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  exact Filter.Eventually.of_forall norm_radial

/-- The ambient orthogonal projection at a point of the radius-√n sphere. -/
def proj (x : Amb n) : End n :=
  ContinuousLinearMap.id ℝ (Amb n) - (n : ℝ)⁻¹ • (innerSL ℝ x).smulRight x

theorem proj_apply (x z : Amb n) :
    proj x z = z - (n : ℝ)⁻¹ • (⟪x, z⟫_ℝ • x) := rfl

/-- Round gradient of the restriction. -/
def gradS (f : Amb n → ℝ) (x : Amb n) : Amb n := proj x (gradient f x)

/-- Round covariant derivative, extended by zero in the normal direction. -/
def covD (Y : Amb n → Amb n) (x : Amb n) : End n :=
  (proj x).comp ((fderiv ℝ Y x).comp (proj x))

/-- Intrinsic Hessian in endomorphism form. -/
def hessS (f : Amb n → ℝ) : Amb n → End n := covD (gradS f)

/-- Intrinsic round divergence. -/
def divS (Y : Amb n → Amb n) (x : Amb n) : ℝ :=
  LinearMap.trace ℝ (Amb n) (covD Y x).toLinearMap

/-- Laplace–Beltrami operator with nonpositive spectrum. -/
def lapS (f : Amb n → ℝ) : Amb n → ℝ := divS (gradS f)

/-- Smooth density times probability area. -/
def weighted (ρ : Amb n → ℝ) : Measure (Amb n) :=
  (round n).withDensity (fun x => ENNReal.ofReal (ρ x))

/-- Strict positive definiteness is required only on tangent vectors. -/
def SmoothPair (ρ : Amb n → ℝ) (A : Amb n → End n) : Prop :=
  ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ A ∧ IsStress (weighted ρ) A ∧
  ∀ x, ‖x‖ = Real.sqrt n → 0 < ρ x ∧ Admissible x (A x) ∧
    ∀ u : Amb n, ⟪u, x⟫_ℝ = 0 → u ≠ 0 → 0 < ⟪A x u, u⟫_ℝ

/-- Positive scalar operator of the paper, scaled by s. -/
def Xop (s : ℝ) (ρ f : Amb n → ℝ) (x : Amb n) : ℝ := -(s * lapS f x) / ρ x

/-- Positive scalar stress operator on smooth functions. -/
def Lop (A : Amb n → End n) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  -LinearMap.trace ℝ (Amb n) ((A x).comp (hessS f x)).toLinearMap

/-- Tangent trace-one complementary stress. -/
def complement (A : Amb n → End n) (x : Amb n) : End n := proj x - A x

end YauGap
