module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Definitions from the construction in Proposition 7.1. The intrinsic
heat evolution and scalar kernel are arguments so that the same expressions
can be reused with their genuine geometric constructions. -/

@[expose] public noncomputable section

namespace YauGap.Moving

open MeasureTheory Set Filter
open scoped Topology

variable {α : Type*} [MeasurableSpace α]

/-- The nonnegative quartic of the positive part of the obstacle. -/
def obstacleWeight (b : ℝ) (u : α → ℝ) (x : α) : ℝ :=
  (max (u x - b) 0)^4

/-- The source law of the quartic obstacle. -/
def obstacleMeasure (τ : Measure α) (b : ℝ) (u : α → ℝ) : Measure α :=
  τ.withDensity (fun x => ENNReal.ofReal (obstacleWeight b u x))

theorem obstacleWeight_nonneg (b : ℝ) (u : α → ℝ) (x : α) :
    0 ≤ obstacleWeight b u x := by
  unfold obstacleWeight
  positivity

theorem obstacleWeight_le_of_le {b : ℝ} {u q : α → ℝ} {x : α} (huq : u x ≤ q x) :
    obstacleWeight b u x ≤ obstacleWeight b q x := by
  unfold obstacleWeight
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right huq _) le_rfl) _

/-- Intrinsic heat average on the interval `[θ,2θ]` in the Bellman equation. -/
def obstacleForcing (θ : ℝ) (S : ℝ → Lp ℝ 2 (μ : Measure α) → Lp ℝ 2 μ)
    (q : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  θ⁻¹ • ∫ r in θ..2 * θ, S r q

/-- Intrinsic resolvent average of the absolute value of the input. -/
def auxiliaryHeat (θ : ℝ) (Sabs : ℝ → α → ℝ) (l : ℝ) (x : α) : ℝ :=
  ∫ w in Ioi 0, Real.exp (-w) * Sabs (θ - 2 * l + θ * w) x

/-- Positive evolving correction to the obstacle weight. -/
def auxiliaryWeight (C θ : ℝ) (Sabs : ℝ → α → ℝ) (l : ℝ) (x : α) : ℝ :=
  C * l^4 * (auxiliaryHeat θ Sabs l x)^4

/-- The scalar density from the two sources at heat time `l`. -/
def heatDensity (ω : Measure α) (ρ W : α → ℝ) (R : ℝ → α → ℝ)
    (kernel : ℝ → α → α → ℝ) (l : ℝ) (x : α) : ℝ :=
  ∫ y, kernel l x y * ρ y * (W y + R l y) ∂ω

/-- The ceiling on the moving positive heat scale. -/
def scaleCeiling (s l : ℝ) : ℝ := s / l^48

/-- The saturated scale at the unaveraged heat time. -/
def saturatedScale (s U : ℝ) (cutoff : ℝ → ℝ) (density : ℝ → α → ℝ)
    (l : ℝ) (x : α) : ℝ :=
  if l ≤ U then scaleCeiling s l * cutoff (l * density l x / scaleCeiling s l)
  else scaleCeiling s l

/-- The time average with density `96 z⁻⁹⁷ dz` on `z ≥ 1`, in actual heat
time `l = t z`. Removing the singleton endpoint does not change the integral. -/
def scaleAverage (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  96 * t^96 * ∫ l in Ioi t, m l / l^97

/-- The averaged positive heat scale. -/
def movingScale (s U : ℝ) (cutoff : ℝ → ℝ) (density : ℝ → α → ℝ)
    (t : ℝ) (x : α) : ℝ :=
  scaleAverage (fun l => saturatedScale s U cutoff density l x) t

/-- Logarithmic time primitive used in the projected time identity. -/
def scalePrimitive (v : ℝ → α → ℝ) (t : ℝ) (x : α) : ℝ :=
  ∫ l in Ioo 0 t, v l x / l

def centralBand (c₀ C₀ s : ℝ) (v : ℝ → α → ℝ) (t : ℝ) : Set α :=
  {x | c₀ * s ≤ v t x ∧ v t x ≤ C₀ * s}

def dyadicBand (s : ℝ) (v : ℝ → α → ℝ) (j : ℤ) (t : ℝ) : Set α :=
  {x | (2 : ℝ)^j ≤ v t x / s ∧ v t x / s < (2 : ℝ)^(j + 1)}

def timeKernel (t l : ℝ) : ℝ := min 1 ((t / l)^96)

def cutoffTime (t : ℝ) : ℝ := t ^ (11 / 12 : ℝ)

end YauGap.Moving
