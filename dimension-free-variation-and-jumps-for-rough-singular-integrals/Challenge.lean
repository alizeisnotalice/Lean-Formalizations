module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PTZ.R324

/-- Euclidean space of dimension d. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Angular variables on the Euclidean unit sphere. -/
abbrev Direction (d : ℕ) := ↥(sphere (0 : Space d) 1)

/-- Surface probability from polar decomposition of Lebesgue measure. -/
def sigma (d : ℕ) : Measure (Direction d) :=
  let μ := (volume : Measure (Space d)).toSphere
  (μ univ)⁻¹ • μ

/-- Young function used for the L log L class. -/
def phi (u : ℝ) : ℝ := u * Real.log (Real.exp 1 + u)

variable {d : ℕ}

/-- Luxemburg norm. The infimum of an empty admissible set is infinity. -/
def lux (Ω : Direction d → ℂ) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (_ : 0 < a)
    (_ : (∫⁻ θ, ENNReal.ofReal (phi (‖Ω θ‖ / a)) ∂sigma d) ≤ 1), ENNReal.ofReal a

/-- An angular L log L kernel satisfying mean zero. Real kernels embed into the complex ones. -/
def Angular (Ω : Direction d → ℂ) : Prop :=
  AEStronglyMeasurable Ω (sigma d) ∧ lux Ω < ∞ ∧ (∫ θ, Ω θ ∂sigma d) = 0

/-- The finite annular integral in (1), in polar coordinates. -/
def annulus (Ω : Direction d → ℂ) (f : Space d → ℂ) (x : Space d) (ε R : ℝ) : ℂ :=
  ∫ θ, Ω θ * (∫ r in Ioo ε R, r⁻¹ • f (x - r • (θ : Space d))) ∂sigma d

/-- The full tail above a positive cutoff. -/
def tail (Ω : Direction d → ℂ) (f : Space d → ℂ) (x : Space d) (ε : ℝ) : ℂ :=
  ∫ θ, Ω θ * (∫ r in Ioi ε, r⁻¹ • f (x - r • (θ : Space d))) ∂sigma d

/-- Absolute tail integrability at a point, simultaneously for all positive cutoffs. -/
def HasTails (Ω : Direction d → ℂ) (f : Space d → ℂ) (x : Space d) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Integrable (fun z : Direction d × ℝ => Ω z.1 * (z.2⁻¹ • f (x - z.2 • (z.1 : Space d))))
      ((sigma d).prod (volume.restrict (Ioi ε)))

/-- An ordered list of disjoint intervals, permitting a common endpoint. -/
def OrderedPairs {m : ℕ} (s t : Fin m → ℝ) : Prop :=
  (∀ i, 0 < s i ∧ s i < t i) ∧ ∀ i j, i < j → t i ≤ s j

/-- The q-variation of a scalar path on the positive real axis. -/
def variation (q : ℝ) (a : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (_ : 1 ≤ m) (s : Fin m → ℝ) (t : Fin m → ℝ) (_ : OrderedPairs s t),
    (∑ i : Fin m, ENNReal.ofReal ‖a (t i) - a (s i)‖ ^ q) ^ (1 / q)

/-- The strict disjoint-pair jump count, with the empty list contributing zero. -/
def jumps (lam : ℝ) (a : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (s : Fin m → ℝ) (t : Fin m → ℝ) (_ : OrderedPairs s t)
    (_ : ∀ i, lam < ‖a (t i) - a (s i)‖), (m : ℝ≥0∞)

/-- Lᵖ norm of the pointwise maximal annular truncation. -/
def maximalNorm (p : ℝ) (Ω : Direction d → ℂ) (f : Space d → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => ⨆ (ε : ℝ) (R : ℝ) (_ : 0 < ε) (_ : ε < R),
    ENNReal.ofReal ‖annulus Ω f x ε R‖) (ENNReal.ofReal p) volume

/-- Lᵖ norm of the variation of the path of tails. -/
def variationNorm (p q : ℝ) (Ω : Direction d → ℂ) (f : Space d → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => variation q (tail Ω f x)) (ENNReal.ofReal p) volume

/-- The jump supremum over thresholds is outside the Lᵖ norm. -/
def jumpNorm (p : ℝ) (Ω : Direction d → ℂ) (f : Space d → ℂ) : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : 0 < lam),
    eLpNorm (fun x => ENNReal.ofReal lam * jumps lam (tail Ω f x) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal p) volume

/-- Theorem 2.1. The annular maximal function, variation, jumps and principal value
satisfy dimension-free bounds. Only the bound involving variation needs q. -/
theorem theorem_2_1 (p : ℝ) (hp : 1 < p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ q : ℝ, 2 < q → ∃ Cpq : ℝ, 0 < Cpq ∧
      ∀ (d : ℕ) (_ : 2 ≤ d) (Ω : Direction d → ℂ) (f : Space d → ℂ),
        Angular Ω → MemLp f (ENNReal.ofReal p) volume →
        let A := lux Ω * eLpNorm f (ENNReal.ofReal p) volume
        (∀ᵐ x ∂volume, HasTails Ω f x) ∧
        maximalNorm p Ω f + variationNorm p q Ω f + jumpNorm p Ω f ≤ ENNReal.ofReal Cpq * A ∧
        maximalNorm p Ω f + jumpNorm p Ω f ≤ ENNReal.ofReal Cp * A ∧
        ∃ g : Space d → ℂ, (∀ᵐ x ∂volume, Tendsto (tail Ω f x) (𝓝[>] 0) (𝓝 (g x))) ∧
          MemLp g (ENNReal.ofReal p) volume ∧
          eLpNorm g (ENNReal.ofReal p) volume ≤ ENNReal.ofReal Cp * A := by
  sorry

end PTZ.R324
