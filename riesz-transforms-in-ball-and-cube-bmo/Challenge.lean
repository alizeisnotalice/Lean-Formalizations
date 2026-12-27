module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace PTZ.R248

/-- The physical space with its Euclidean metric and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The range of the full Riesz vector, with Euclidean length. -/
abbrev Target (𝕜 : Type) [RCLike 𝕜] (d : ℕ) := EuclideanSpace 𝕜 (Fin d)

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- The two bases consist of all open Euclidean balls or all open parallel cubes. -/
inductive BasisKind where
  /-- All open Euclidean balls. -/
  | balls
  /-- All open cubes parallel to the coordinate axes. -/
  | cubes

/-- A member of the given basis of radius or half side length r. -/
def region (b : BasisKind) (z : Space d) (r : ℝ) : Set (Space d) :=
  match b with
  | .balls => ball z r
  | .cubes => {x | ∀ j : Fin d, |x j - z j| < r}

/-- The centered BMO seminorm with the probability measure on each set. -/
def bmo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasisKind) (p : ℕ) (g : Space d → E) : ℝ≥0∞ :=
  ⨆ (z : Space d) (r : ℝ) (_ : 0 < r),
    let μ : Measure (Space d) := volume.restrict (region b z r)
    eLpNorm (fun x => g x - average μ g) p ((μ univ)⁻¹ • μ)

/-- The constant multiplying the vector kernel in dimension d. -/
def coeff (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)

/-- Coordinate j of the normalized principal value kernel. -/
def kernel (j : Fin d) (x : Space d) : ℝ := coeff d * x j / ‖x‖ ^ (d + 1)

/-- A truncation on bounded inputs with the value of the far kernel at the origin
subtracted to fix a representative modulo constants. -/
def truncation (f : Space d → 𝕜) (x : Space d) (ε : ℝ) : Target 𝕜 d :=
  WithLp.toLp 2 fun j : Fin d =>
    ∫ y : Space d,
      ((if ε < ‖x - y‖ then kernel j (x - y) else 0) -
       (if 1 < ‖y‖ then kernel j (-y) else 0)) • f y

/-- A locally integrable representative of the principal value on the whole space. -/
def IsRiesz (f : Space d → 𝕜) (g : Space d → Target 𝕜 d) : Prop :=
  LocallyIntegrable g volume ∧
    ∀ᵐ x ∂volume, Tendsto (truncation f x) (𝓝[>] 0) (𝓝 (g x))

/-- The closed unit ball of scalar L-infinity, using almost everywhere bounds. -/
def UnitInput (f : Space d → 𝕜) : Prop :=
  AEStronglyMeasurable f volume ∧ ∀ᵐ x ∂volume, ‖f x‖ ≤ 1

open scoped Classical in
/-- The L-infinity to BMO-p norm of the projected Riesz vector. A missing
principal-value representative anywhere on the unit ball gives infinite norm. -/
def opNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : BasisKind) (p : ℕ) (P : Target 𝕜 d → E) : ℝ≥0∞ :=
  if (∀ f : Space d → 𝕜, UnitInput f → ∃ g, IsRiesz f g) then
    ⨆ (f : Space d → 𝕜) (_ : UnitInput f) (g : Space d → Target 𝕜 d) (_ : IsRiesz f g),
      bmo b p (P ∘ g)
  else ⊤

/-- Theorem 1.1. Both norms grow like the square root of log(d+2), uniformly in
the two bases and exponents. The first coordinate is indexed by zero. -/
theorem theorem_1_1 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (d : ℕ) (hd : 1 ≤ d) (b : BasisKind) (p : ℕ),
        p = 1 ∨ p = 2 →
        let first := opNorm b p (fun v : Target 𝕜 d => v ⟨0, hd⟩)
        let full := opNorm b p (fun v : Target 𝕜 d => v)
        let scale := Real.sqrt (Real.log ((d : ℝ) + 2))
        ENNReal.ofReal (c * scale) ≤ first ∧ first ≤ full ∧ full ≤ ENNReal.ofReal (C * scale) := by
  sorry

end PTZ.R248
