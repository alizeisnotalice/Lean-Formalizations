module

public import Gap.Core.Round
public import Gap.Selection.EntropyFlow
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The actual sphere and heat quantities in §3

The target predicates use the round Laplace–Beltrami operator and probability
volume. The existence and gradient estimates for the classical heat kernel
are separate analytic obligations.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

variable {n : ℕ}

abbrev RoundKernel (n : ℕ) := ℝ → Amb n → Amb n → ℝ

/-- The pointwise integral action of the heat kernel relative to round
probability volume. Time zero is the identity. -/
def heatApply (K : RoundKernel n) (t : ℝ) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  if t = 0 then f x else ∫ y, K t x y * f y ∂round n

/-- Classical heat evolution, with pointwise equality of its generator to
the round Laplace–Beltrami operator, and the given initial function. -/
def SolvesRoundHeat (f : Amb n → ℝ) (u : ℝ → Amb n → ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × Amb n => u q.1 q.2)
    (Ici (0 : ℝ) ×ˢ {x | ‖x‖ = Real.sqrt n}) ∧
  (∀ t > 0, ContDiff ℝ ∞ (u t)) ∧
  (∀ x, ‖x‖ = Real.sqrt n → u 0 x = f x) ∧
  ∀ t > 0, ∀ x, ‖x‖ = Real.sqrt n →
    HasDerivAt (fun r => u r x) (lapS (u t) x) t

/-- Analytic obligations that identify an actual positive heat kernel.
Spatial regularity here is expressed using smooth ambient extensions. -/
def IsRoundHeatKernel (K : RoundKernel n) : Prop :=
  (∀ t > 0, ContDiff ℝ ∞ (fun p : Amb n × Amb n => K t p.1 p.2)) ∧
  (∀ t > 0, ∀ x y, ‖x‖ = Real.sqrt n → ‖y‖ = Real.sqrt n →
    0 < K t x y ∧ K t x y = K t y x) ∧
  (∀ t > 0, ∀ x, ‖x‖ = Real.sqrt n → (∫ y, K t x y ∂round n) = 1) ∧
  ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f → SolvesRoundHeat f (fun t => heatApply K t f)

/-- A tensor with bounded first variation as in Proposition 3.2, on an
arbitrary finite measure. Using an endomorphism density implements
`T = A σ` and `div T = F σ`. -/
def HasFirstVariationStress (σ : Measure (Amb n)) (A : Amb n → End n)
    (F : Amb n → Amb n) (K : ℝ) : Prop :=
  IsFiniteMeasure σ ∧ (∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) ∧
  AEStronglyMeasurable A σ ∧ (∀ᵐ x ∂σ, Admissible x (A x)) ∧
  MemLp F 2 σ ∧ (∀ᵐ x ∂σ, ⟪F x,x⟫_ℝ = 0) ∧
  σ.real univ + (∫ x, ‖F x‖^2 ∂σ) ≤ K ∧
  ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
    (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
    -(∫ x, stressDivTest A Y x ∂σ) = ∫ x, ⟪F x,Y x⟫_ℝ ∂σ

/-- The supremum norm on the round sphere. -/
def roundSupNorm (f : Amb n → ℝ) : ℝ :=
  sSup ((fun x => |f x|) '' {x | ‖x‖ = Real.sqrt n})

/-- The target of Lemma 3.1 with the stated Ricci-one exponent. -/
def lemma31Target (K : RoundKernel n) : Prop :=
  (∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
    entropy (round n) (fun x => (g x)^2) ≤ 2*(∫ x, ‖gradS g x‖^2 ∂round n)) ∧
  ∀ (p₀ : ℝ), 1 < p₀ → ∀ g : Amb n → ℝ, MemLp g (ENNReal.ofReal p₀) (round n) →
    ∀ t ≥ 0,
      eLpNorm (heatApply K t g) (ENNReal.ofReal (heatExponent p₀ t)) (round n) ≤
        eLpNorm g (ENNReal.ofReal p₀) (round n)

/-- The target of Proposition 3.2. The order of quantifiers puts the constant
before the dimension, finite measure, tensor, first variation and test. -/
def proposition32Target (Kernels : ∀ n, RoundKernel n) : Prop :=
  ∀ budget : ℝ, 0 ≤ budget → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (σ : Measure (Amb n)) (A : Amb n → End n) (F : Amb n → Amb n),
      HasFirstVariationStress σ A F budget →
      ∀ φ : Amb n → ℝ, ContDiff ℝ ∞ φ → ∀ h : ℝ, 0 < h → h ≤ 1/2 →
      |∫ x, (φ x - heatApply (Kernels n) h φ x) ∂σ| ≤
        C*(roundSupNorm φ/(1+|Real.log h|) +
          h^(1/8 : ℝ) * Real.sqrt (∫ x, ‖gradS φ x‖^2 ∂round n))

end YauGap.Selection
