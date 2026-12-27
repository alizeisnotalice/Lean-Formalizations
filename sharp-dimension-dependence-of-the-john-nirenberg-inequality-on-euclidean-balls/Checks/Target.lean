module

public import EuclideanBallJN.Basic

@[expose] public section
open MeasureTheory Metric
open scoped ENNReal
open EuclideanBallJN (Ball)
noncomputable section

/-! Separate transcription of the four claims, using only the center, radius
and positivity fields from the library. -/
namespace BallTarget
variable {d : ℕ}

def setOfBall (B : Ball d) := Metric.ball B.center B.radius

def avg (B : Ball d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⨍ x in setOfBall B, f x ∂volume

def valid (parent quadratic : Bool) (d : ℕ) (D : ℝ) : Prop :=
  ∀ (Q : Ball d) (f : EuclideanSpace ℝ (Fin d) → ℝ),
  (if parent then MemLp f (if quadratic then 2 else 1) (volume.restrict (setOfBall Q))
    else ∀ B : Ball d, MemLp f (if quadratic then 2 else 1) (volume.restrict (setOfBall B))) →
  (⨆ (B : Ball d) (_ : if parent then setOfBall B ⊆ setOfBall Q else True),
    ENNReal.ofReal (if quadratic then
      Real.sqrt (avg B (fun x => (f x - avg B f)^2)) else avg B (fun x => |f x - avg B f|))) ≤ 1 →
  ∀ t : ℝ, 0 < t →
    volume.real (setOfBall Q ∩ {x | t < |f x - avg Q f|}) / volume.real (setOfBall Q) ≤
      2 * Real.exp (-t/D)

def denom (parent quadratic : Bool) (d : ℕ) : ℝ≥0∞ :=
  ⨅ (D : ℝ) (_ : 0 < D) (_ : valid parent quadratic d D), ENNReal.ofReal D

def order (parent quadratic : Bool) (r : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ n : ℕ, ∀ d : ℕ, n ≤ d →
    0 < r d ∧ ENNReal.ofReal (c * r d) ≤ denom parent quadratic d ∧
      denom parent quadratic d ≤ ENNReal.ofReal (C * r d)

def local_one := order true false (fun d => Real.sqrt d)
def local_two := order true true (fun d => Real.sqrt d)
def global_one := order false false (fun d => Real.log d / Real.log (Real.log d))
def global_two := order false true (fun d => Real.log d / Real.log (Real.log d))

open EuclideanBallJN
example : SharpOrder .parent .one localRate = local_one := rfl
example : SharpOrder .parent .two localRate = local_two := rfl
example : SharpOrder .whole .one globalRate = global_one := rfl
example : SharpOrder .whole .two globalRate = global_two := rfl

/-- Direct real-power formulation, quantified over all tests. -/
def realDenom (parent : Bool) (p : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ⨅ (D : ℝ) (_ : 0 < D) (_ : ∀ (Q : Ball d) (f : EuclideanSpace ℝ (Fin d) → ℝ),
    (if parent then MemLp f (ENNReal.ofReal p) (volume.restrict (setOfBall Q))
     else ∀ B : Ball d, MemLp f (ENNReal.ofReal p) (volume.restrict (setOfBall B))) →
    (⨆ (B : Ball d) (_ : if parent then setOfBall B ⊆ setOfBall Q else True),
      ENNReal.ofReal ((avg B (fun x => |f x - avg B f| ^ p)) ^ p⁻¹)) ≤ 1 →
    ∀ t : ℝ, 0 < t →
      volume.real (setOfBall Q ∩ {x | t < |f x - avg Q f|}) / volume.real (setOfBall Q) ≤
        2 * Real.exp (-t / D)), ENNReal.ofReal D

open Real in
def uniform : Prop :=
  ∃ n : ℕ, ∀ d : ℕ, n ≤ d → ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
    ENNReal.ofReal ((1/66048) * √(d:ℝ)) ≤ realDenom true p d ∧
    realDenom true p d ≤ ENNReal.ofReal (64000000 * √(d:ℝ)) ∧
    ENNReal.ofReal ((1/8192) * (log d / log (log d))) ≤ realDenom false p d ∧
    realDenom false p d ≤ ENNReal.ofReal (65536 * (log d / log (log d)))

end BallTarget
