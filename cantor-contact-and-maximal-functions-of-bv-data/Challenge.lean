module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology ContDiff

namespace PTZ.R136

/-- Euclidean space with its usual Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Finite-dimensional vector measures used for distributional derivatives. -/
abbrev Derivative (d : ℕ) := VectorMeasure (Space d) (Space d)

variable {d : ℕ}

/-- A finite distributional derivative of a locally integrable real function. -/
def HasDerivative (u : Space d → ℝ) (D : Derivative d) : Prop :=
  LocallyIntegrable u volume ∧ D.variation univ < ⊤ ∧
    ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ᵛ x, φ x ∂•D) = -(∫ x, u x • gradient φ x)

/-- A global BV input together with its derivative. -/
def BV (u : Space d → ℝ) (D : Derivative d) : Prop :=
  Integrable u volume ∧ HasDerivative u D

/-- A measurable Lebesgue-null carrier of the singular part of a derivative.
The restriction to the complement is absolutely continuous. -/
def SingularCarrier (D : Derivative d) (Z : Set (Space d)) : Prop :=
  MeasurableSet Z ∧ volume Z = 0 ∧ D.variation.restrict Zᶜ ≪ volume

/-- Vanishing relative density of a set at a point. -/
def DensityZero (A : Set (Space d)) (x : Space d) : Prop :=
  Tendsto (fun r : ℝ => volume.real (A ∩ ball x r) / volume.real (ball x r)) (𝓝[>] 0) (𝓝 0)

/-- Approximate convergence to a finite value. -/
def ApproxValue (u : Space d → ℝ) (x : Space d) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → DensityZero {y | ε < |u y - a|} x

/-- Approximate upper limit of a nonnegative function, allowing infinity. -/
def upper (g : Space d → ℝ) (x : Space d) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : DensityZero {y | t < g y} x), ENNReal.ofReal t

/-- At approximate continuity points the upper limit equals the precise value of g ≥ 0. -/
def precise (g : Space d → ℝ) (x : Space d) : ℝ := (upper g x).toReal

/-- Approximate trace on the half-space pointing in direction e. -/
def Trace (u : Space d → ℝ) (x e : Space d) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    DensityZero {y | 0 < inner ℝ (y - x) e ∧ ε < |u y - a|} x

/-- The oriented approximate jump condition, with the higher trace in direction e. -/
def JumpNormal (u : Space d → ℝ) (x e : Space d) : Prop :=
  ‖e‖ = 1 ∧ ∃ a b : ℝ, a < b ∧ Trace u x (-e) a ∧ Trace u x e b

/-- The approximate jump set of a real function. -/
def jumpSet (u : Space d → ℝ) : Set (Space d) := {x | ∃ e, JumpNormal u x e}

/-- The diffuse variation is total variation off the approximate jump set. -/
def diffuse (g : Space d → ℝ) (D : Derivative d) : Measure (Space d) :=
  D.variation.restrict (jumpSet g)ᶜ

/-- Cantor variation is the singular variation off the approximate jump set. -/
def cantor (u : Space d → ℝ) (D : Derivative d) (Z : Set (Space d)) : Measure (Space d) :=
  D.variation.restrict (Z ∩ (jumpSet u)ᶜ)

/-- Single-scale average supremum for the nonnegative input g. -/
def scaleMax (α : ℝ) (g : Space d → ℝ) (x : Space d) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (z : Space d) (_ : ‖z - x‖ ≤ α * s),
    ENNReal.ofReal (⨍ y in ball z s, g y)

/-- The full aperture maximal function applied to u. -/
def maximal (α : ℝ) (u : Space d → ℝ) (x : Space d) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 < s), scaleMax α (fun y => |u y|) x s

/-- Real representative of the maximal function at points of finiteness. -/
def output (α : ℝ) (u : Space d → ℝ) (x : Space d) : ℝ := (maximal α u x).toReal

/-- The signed quotient in Theorem 1.1 on the dyadic sequence. -/
def quotient (α : ℝ) (g : Space d → ℝ) (D : Derivative d) (x : Space d) (k : ℕ) : EReal :=
  let s : ℝ := ((2 : ℝ) ^ k)⁻¹
  let denom := s ^ (1 - (d : ℤ)) * D.variation.real (ball x (4 * s))
  (((scaleMax α g x s).toReal - precise g x) / denom : ℝ)

/-- Theorem 1.1. A uniform positive dyadic limsup holds on the diffuse part
of D|u|. Strict detachment holds almost everywhere for the Cantor variation of u. -/
theorem theorem_1_1 (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u : Space d → ℝ) (Du : Derivative d), BV u Du →
      let g := fun y => |u y|
      (∃ Dg : Derivative d, BV g Dg ∧
        ∀ᵐ x ∂(diffuse g Dg), ApproxValue g x (precise g x) ∧
          (∀ s : ℝ, 0 < s → 0 < Dg.variation (ball x (4 * s))) ∧
          (c : EReal) ≤ limsup (quotient α g Dg x) atTop) ∧
      ∃ Z, SingularCarrier Du Z ∧ ∀ᵐ x ∂(cantor u Du Z), upper g x < maximal α u x := by
  sorry

/-- Hausdorff measure normalized to agree with Euclidean volume on k-planes.
Mathlib uses sums of diameter to the power k without the ball factor. -/
def normalizedHausdorff (k : ℕ) : Measure (Space d) :=
  let a := (k : ℝ) / 2
  ENNReal.ofReal (Real.pi ^ a / (Real.Gamma (a + 1) * 2 ^ k)) •
    (Measure.hausdorffMeasure (k : ℝ) : Measure (Space d))

/-- The restriction of normalized codimension-one measure to the jump set of g. -/
def surface (g : Space d → ℝ) : Measure (Space d) :=
  (normalizedHausdorff (d := d) (d - 1)).restrict (jumpSet g)

/-- The oriented jump density, formed with the pointwise maximal value. -/
def jumpDensity (α : ℝ) (u : Space d → ℝ) (ν : Space d → Space d) (x : Space d) : Space d :=
  max (precise (fun y => |u y|) x - output α u x) 0 • ν x

/-- Equality of the singular derivative with the stated jump measure on all Borel sets. -/
def SingularFormula (α : ℝ) (u : Space d → ℝ) : Prop :=
  let g := fun y => |u y|
  (∀ᵐ x ∂volume, maximal α u x < ⊤) ∧
  (∀ᵐ x ∂(surface g), maximal α u x < ⊤ ∧ upper g x < ⊤) ∧
  ∃ (D : Derivative d) (Z : Set (Space d)) (ν : Space d → Space d),
    HasDerivative (output α u) D ∧ SingularCarrier D Z ∧
    (∀ x ∈ jumpSet g, JumpNormal g x (ν x)) ∧
    Integrable (jumpDensity α u ν) (surface g) ∧
    ∀ S : Set (Space d), MeasurableSet S →
      D (S ∩ Z) = ∫ x in S, jumpDensity α u ν x ∂(surface g)

/-- Local Sobolev regularity with a globally integrable weak gradient and the indicated bound. -/
def SobolevEstimate (α C : ℝ) (u : Space d → ℝ) (Du : Derivative d) : Prop :=
  (∀ᵐ x ∂volume, maximal α u x < ⊤) ∧ LocallyIntegrable (output α u) volume ∧
    ∃ H : Space d → Space d, Integrable H volume ∧
      (∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, φ x • H x) = -(∫ x, output α u x • gradient φ x)) ∧
      eLpNorm H 1 volume ≤ ENNReal.ofReal C * Du.variation univ

/-- Theorem 1.2. The exact singular derivative formula holds at every positive aperture.
The uniform BV-to-Sobolev estimate holds precisely at apertures at least one. -/
theorem theorem_1_2 (hd : 2 ≤ d) (α : ℝ) (hα : 0 < α) :
    (∀ (u : Space d → ℝ) (Du : Derivative d), BV u Du → SingularFormula α u) ∧
    ((∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ) (Du : Derivative d),
       BV u Du → SobolevEstimate α C u Du) ↔ 1 ≤ α) := by
  sorry

end PTZ.R136
