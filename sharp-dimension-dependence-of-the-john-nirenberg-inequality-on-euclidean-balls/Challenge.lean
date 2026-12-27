module

public import Mathlib

/-!
# Sharp dimension dependence of the John–Nirenberg inequality on Euclidean balls

Hexagon 2612.06035v2, Yibo Peng, Haotian Tang and Zhihao Zheng.

All balls have positive real radius. Local hypotheses constrain the function only
on the specified parent. The Gaussian scale is the root mean square radius.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Q18

/-- The Euclidean space of real dimension d with its Euclidean norm and Lebesgue volume. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- A solid Euclidean ball with arbitrary center and finite positive radius. -/
def IsBall (B : Set (E d)) : Prop :=
  ∃ (z : E d) (r : ℝ), 0 < r ∧ B = Metric.ball z r

/-- The unit ball U centered at the origin in dimension d. -/
def unitBall (d : ℕ) : Set (E d) :=
  Metric.ball (0 : E d) 1

/-- The probability P_B obtained by normalizing Lebesgue measure on B. -/
def uniform (B : Set (E d)) : Measure (E d) :=
  ProbabilityTheory.cond volume B

/-- The average f_B with respect to P_B. -/
def ballMean (f : E d → ℝ) (B : Set (E d)) : ℝ :=
  ∫ x, f x ∂(uniform B)

/-- The normalized Lᵖ mean oscillation about f_B for a real exponent p. -/
def oscillation (p : ℝ) (f : E d → ℝ) (B : Set (E d)) : ℝ :=
  Real.rpow (∫ x, Real.rpow (|f x - ballMean f B|) p ∂(uniform B)) (1 / p)

/-- Membership in Lᵖ on the parent Q and the bound N_{p,Q}(f) ≤ K.
The subballs include Q. There is no hypothesis on f outside Q. -/
def LocalBound (p K : ℝ) (f : E d → ℝ) (Q : Set (E d)) : Prop :=
  MemLp f (ENNReal.ofReal p) (volume.restrict Q) ∧
    ∀ B : Set (E d), IsBall B → B ⊆ Q → oscillation p f B ≤ K

/-- Local Lᵖ membership throughout ℝᵈ and the bound N_p(f) ≤ K on all balls. -/
def GlobalBound (p K : ℝ) (f : E d → ℝ) : Prop :=
  ∀ B : Set (E d), IsBall B →
    MemLp f (ENNReal.ofReal p) (volume.restrict B) ∧ oscillation p f B ≤ K

/-- The strict tail probability of |X − a| at level t under P. -/
def tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (a t : ℝ) : ℝ :=
  P.real {x | t < |X x - a|}

/-- The strict tail on Q centered at the ball average. -/
def ballTail (f : E d → ℝ) (Q : Set (E d)) (t : ℝ) : ℝ :=
  tail (uniform Q) f (ballMean f Q) t

/-- Equation (1.1) on Q with fixed prefactor two and denominator D. -/
def FixedTail (f : E d → ℝ) (Q : Set (E d)) (D : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ballTail f Q t ≤ 2 * Real.exp (-t / D)

/-- Infimum of the positive real denominators valid for every parent ball and every
locally admissible function on that ball. An empty feasible set has infimum infinity. -/
def localDenominator (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ D : ℝ, 0 < D ∧ v = ENNReal.ofReal D ∧
    ∀ Q : Set (E d), IsBall Q → ∀ f : E d → ℝ, LocalBound p 1 f Q → FixedTail f Q D}

/-- Infimum of the positive real denominators valid for every globally admissible
function on every ball, again with the fixed prefactor two. -/
def globalDenominator (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ D : ℝ, 0 < D ∧ v = ENNReal.ofReal D ∧
    ∀ f : E d → ℝ, GlobalBound p 1 f → ∀ Q : Set (E d), IsBall Q → FixedTail f Q D}

/-- Theorem 1.1, equations (1.2) and (1.3). Both comparisons use the same absolute
constants and threshold, uniformly over the full real interval 1 ≤ p ≤ 2. -/
theorem sharp_dimension_dependence :
    ∃ (c C : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < C ∧ 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
        ENNReal.ofReal (c * Real.sqrt d) ≤ localDenominator d p ∧
        localDenominator d p ≤ ENNReal.ofReal (C * Real.sqrt d) ∧
        ENNReal.ofReal (c * Real.log d / Real.log (Real.log d)) ≤ globalDenominator d p ∧
        globalDenominator d p ≤ ENNReal.ofReal (C * Real.log d / Real.log (Real.log d)) := by
  sorry

/-- The bounded Borel class used in the Gaussian argument in Sections 2 and 3. -/
def BoundedBorel (f : E d → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M

/-- The full Gaussian γ_{z,s}, the law of z + (s / √d) G for standard Gaussian G. -/
def gaussian (z : E d) (s : ℝ) : Measure (E d) :=
  (ProbabilityTheory.stdGaussian (E d)).map (fun x => z + (s / Real.sqrt d) • x)

/-- The law ν_{z,s} conditioned on the ball of radius 2s about z. -/
def truncatedGaussian (z : E d) (s : ℝ) : Measure (E d) :=
  ProbabilityTheory.cond (gaussian z s) (Metric.ball z (2 * s))

/-- The mean m(z,s) under the conditioned Gaussian. -/
def interiorMean (f : E d → ℝ) (z : E d) (s : ℝ) : ℝ :=
  ∫ x, f x ∂(truncatedGaussian z s)

/-- Proposition 2.1, equation (2.1). Both bounds are independent of dimension and of
the bound on f. The parent contains the ball of radius 64s about z. -/
theorem interior_exponential_estimate :
    ∃ (c C : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ B₀ : Set (E d), IsBall B₀ →
      ∀ f : E d → ℝ, BoundedBorel f → LocalBound 1 1 f B₀ →
      ∀ (z : E d) (s : ℝ), 0 < s → Metric.ball z (64 * s) ⊆ B₀ →
        (∀ u : ℝ, 0 < u →
          tail (truncatedGaussian z s) f (interiorMean f z s) u ≤ C * Real.exp (-c * u)) ∧
        (∫ x, |f x - interiorMean f z s| ∂(truncatedGaussian z s)) ≤ C := by
  sorry

/-- Subtract f_U inside U and set the result equal to zero outside U. -/
def centeredExtension (f : E d → ℝ) : E d → ℝ :=
  (unitBall d).indicator (fun x => f x - ballMean f (unitBall d))

/-- Lemma 2.2, equation (2.2), under the full Gaussian law. -/
theorem full_gaussian_oscillation :
    ∃ (A : ℝ) (d₀ : ℕ), 1 ≤ A ∧ 1 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ f : E d → ℝ, BoundedBorel f → LocalBound 1 1 f (unitBall d) →
      ∀ z : E d, ‖z‖ ≤ 1 / 2 → ∀ s : ℝ, 0 < s → s ≤ 1 / 64 →
        let g := centeredExtension f
        (∫ x, |g x - (∫ y, g y ∂(gaussian z s))| ∂(gaussian z s)) ≤ A := by
  sorry

/-- Lemma 3.1, equation (3.1), with δ(z) = 1 − ‖z‖ and m_* = m(0,1/128). -/
theorem compare_interior_means :
    ∃ (C₀ : ℝ) (d₀ : ℕ), 0 < C₀ ∧ 1 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ f : E d → ℝ, BoundedBorel f → LocalBound 1 1 f (unitBall d) →
      ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ z : E d, η / 2 ≤ 1 - ‖z‖ →
        |interiorMean f z (η / 256) - interiorMean f 0 (1 / 128)| ≤
          C₀ * Real.sqrt d * Real.log (2 / η) := by
  sorry

/-- Lemma 3.2, equation (3.6). Recenter an arbitrary real random variable at its
mean and recover the fixed prefactor with the stated explicit denominator. -/
theorem restore_prefactor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Integrable X P) (μ a K S : ℝ)
    (hμ : (∫ x, X x ∂P) = μ) (hdev : (∫ x, |X x - μ| ∂P) ≤ 1)
    (hK : 1 ≤ K) (hS : 1 ≤ S)
    (htail : ∀ t : ℝ, 0 < t → tail P X a t ≤ K * Real.exp (-t / S)) :
    let T := 8 * S * Real.log (4 * K)
    let D := max (8 * S) (T / Real.log (2 * T))
    ∀ t : ℝ, 0 < t → tail P X μ t ≤ 2 * Real.exp (-t / D) := by
  sorry

/-- Proposition 4.1. The local witness is bounded and nonnegative on the unit ball.
The probability concerns equality at the displayed height. -/
theorem local_level_set :
    ∃ (c C : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < C ∧ 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∃ F : E d → ℝ,
        (∃ M : ℝ, ∀ x ∈ unitBall d, 0 ≤ F x ∧ F x ≤ M) ∧
        LocalBound 2 C F (unitBall d) ∧ |ballMean F (unitBall d)| ≤ C ∧
        c / (d : ℝ) ^ 64 ≤ (uniform (unitBall d)).real
          {x | F x = (1 / 2 : ℝ) * Real.sqrt d * Real.log d} := by
  sorry

/-- All properties of the global level-set witness in Proposition 5.1, with constants
c and C shared by the oscillation, mean and level-set estimates as in the paper. -/
def GlobalExample (c C : ℝ) (F : E d → ℝ) : Prop :=
  (∃ M : ℝ, ∀ x, 0 ≤ F x ∧ F x ≤ M) ∧
  GlobalBound 2 C F ∧ |ballMean F (unitBall d)| ≤ C ∧
  c / (Real.log d) ^ 2 ≤ (uniform (unitBall d)).real
    {x | F x = (1 / 2 : ℝ) * Real.log d - 2 * Real.log (Real.log d)}

/-- Proposition 5.1. A bounded nonnegative whole-space example with a high level
of probability at least c/(log d)² in U. -/
theorem global_level_set :
    ∃ (c C : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < C ∧ 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∃ F : E d → ℝ, GlobalExample c C F := by
  sorry

/-- A variable-prefactor bound with positive rate λ on every ball, for one function. -/
def RateBound (f : E d → ℝ) (A rate : ℝ) : Prop :=
  ∀ B : Set (E d), IsBall B → ∀ t : ℝ, 0 < t →
    ballTail f B t ≤ A * Real.exp (-rate * t)

/-- Remark 5.2. The bounded Borel estimate has rate c and the general one rate c/2.
The converse includes a normalized global example and the lower bound on every
admissible prefactor at each fixed positive rate. -/
theorem variable_prefactor :
    ∃ (c C c₀ C₁ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < c₀ ∧ 0 < C₁ ∧ 3 ≤ d₀ ∧
      (∀ d : ℕ, 1 ≤ d → ∀ f : E d → ℝ, GlobalBound 1 1 f →
        (BoundedBorel f → RateBound f (C * Real.sqrt d) c) ∧
        RateBound f (C * Real.sqrt d) (c / 2)) ∧
      ∀ d : ℕ, d₀ ≤ d →
        (∃ F : E d → ℝ, GlobalExample c C₁ F ∧
          let g : E d → ℝ := fun x => F x / C₁
          GlobalBound 2 1 g ∧
          c / (Real.log d) ^ 2 ≤ (uniform (unitBall d)).real
            {x | c₀ * Real.log d < g x - ballMean g (unitBall d)}) ∧
        ∀ rate : ℝ, 0 < rate → ∀ A : ℝ,
          (∀ f : E d → ℝ, GlobalBound 2 1 f → RateBound f A rate) →
          c * Real.rpow (d : ℝ) (c₀ * rate) / (Real.log d) ^ 2 ≤ A := by
  sorry

end Q18

end
