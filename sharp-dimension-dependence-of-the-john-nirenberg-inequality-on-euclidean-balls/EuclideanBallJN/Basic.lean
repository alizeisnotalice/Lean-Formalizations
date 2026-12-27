module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

/-- Use the Euclidean norm, including for the balls in the local supremum. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Ball (d : ℕ) where
  center : Point d
  radius : ℝ
  pos : 0 < radius

inductive Moment where
  | one
  | two
  deriving DecidableEq

inductive Domain where
  | parent
  | whole
  deriving DecidableEq

def Moment.power : Moment → ℝ≥0∞
  | .one => 1
  | .two => 2

variable {d : ℕ}

def Ball.region (B : Ball d) := Metric.ball B.center B.radius
def Ball.mass (B : Ball d) : ℝ := volume.real B.region
def Ball.prob (B : Ball d) (E : Set (Point d)) : ℝ :=
  volume.real (B.region ∩ E) / B.mass
def mean (B : Ball d) (f : Point d → ℝ) := ⨍ x in B.region, f x ∂volume

def osc (p : Moment) (B : Ball d) (f : Point d → ℝ) : ℝ :=
  match p with
  | .one => mean B (fun x => |f x - mean B f|)
  | .two => √(mean B (fun x => (f x - mean B f)^2))

def tests (s : Domain) (Q B : Ball d) : Prop :=
  match s with
  | .parent => B.region ⊆ Q.region
  | .whole => True

def space (s : Domain) (p : Moment) (Q : Ball d) (f : Point d → ℝ) : Prop :=
  match s with
  | .parent => MemLp f p.power (volume.restrict Q.region)
  | .whole => ∀ B : Ball d, MemLp f p.power (volume.restrict B.region)

def seminorm (s : Domain) (p : Moment) (Q : Ball d) (f : Point d → ℝ) : ℝ≥0∞ :=
  ⨆ (B : Ball d) (_ : tests s Q B), ENNReal.ofReal (osc p B f)

def tail (Q : Ball d) (f : Point d → ℝ) (t : ℝ) :=
  Q.prob {x | t < |f x - mean Q f|}

def Admissible (s : Domain) (p : Moment) (d : ℕ) (D : ℝ) : Prop :=
  ∀ (Q : Ball d) (f : Point d → ℝ), space s p Q f → seminorm s p Q f ≤ 1 →
  ∀ t : ℝ, 0 < t → tail Q f t ≤ 2 * exp (-t / D)

/-- The empty family of admissible denominators has infimum infinity. -/
def best (s : Domain) (p : Moment) (d : ℕ) : ℝ≥0∞ :=
  ⨅ (D : ℝ) (_ : 0 < D) (_ : Admissible s p d D), ENNReal.ofReal D

def localRate (d : ℕ) := √(d : ℝ)
def globalRate (d : ℕ) := log (d : ℝ) / log (log (d : ℝ))

def SharpOrder (s : Domain) (p : Moment) (rate : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    0 < rate d ∧ ENNReal.ofReal (c * rate d) ≤ best s p d ∧
      best s p d ≤ ENNReal.ofReal (C * rate d)

end EuclideanBallJN
