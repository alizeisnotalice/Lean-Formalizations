module

public import Mathlib

@[expose] public section

/-! Universal Projection Directions of Upper Box Dimension Zero, Hexagon 2612.07287v2. -/

namespace PalomarR339

open MeasureTheory
open scoped ENNReal Classical

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A plane is represented by its orthogonal projector, with the operator norm metric. -/
abbrev Grassmann (d k : ℕ) :=
  {P : Space d →L[ℝ] Space d //
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = k ∧ P = V.starProjection}

/-- The covering criterion for upper box dimension zero on a nonempty compact set. -/
def upperBoxZero {X : Type*} [MetricSpace X] (S : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
    ∃ C : Finset X, (C.card : ℝ) ≤ r ^ (-ε) ∧ ∀ x ∈ S, ∃ y ∈ C, dist x y < r

/-- The infimum over Borel sets of positive mass, denoted by d_* in Section 1. -/
def lowerHausdorffDim {d : ℕ} (σ : Measure (Space d)) : ℝ≥0∞ :=
  ⨅ (F : Set (Space d)) (_ : MeasurableSet F) (_ : 0 < σ F), dimH F

/-- Theorem 1.1. The same probability law works for each fixed source. -/
theorem universal_projection_directions (d k : ℕ) (hk : 1 ≤ k) (hkd : k < d) :
    ∃ ν : Measure (Grassmann d k), IsProbabilityMeasure ν ∧ NoAtoms ν ∧
      IsCompact ν.support ∧ upperBoxZero ν.support ∧
      (∀ E : Set (Space d), AnalyticSet E →
        ∀ᵐ V ∂ν, dimH (V.val '' E) = min (k : ℝ≥0∞) (dimH E)) ∧
      (∀ σ : Measure (Space d), IsFiniteMeasure σ → σ ≠ 0 →
        ∀ᵐ V ∂ν, lowerHausdorffDim (σ.map V.val) = min (k : ℝ≥0∞) (lowerHausdorffDim σ)) := by
  sorry

/-- Sections 2–3. All affine hyperplanes are allowed. -/
def singularAt {D : ℕ} (Θ : Set (Space D)) (θ : Space D) (β r : ℝ) : Prop :=
  ∃ u : Space D, ‖u‖ = 1 ∧ ∃ t : ℝ, ∀ x ∈ Θ, dist x θ < r →
    |inner ℝ u x - t| ≤ β * r

/-- Distinct dyadic radii between the resolution 2^(-j) and 1, inclusive. -/
def singularScales {D : ℕ} (Θ : Set (Space D)) (θ : Space D) (β : ℝ) (j ℓ : ℕ) : Prop :=
  ∃ I : Finset ℕ, ℓ ≤ I.card ∧ ∀ i ∈ I, i ≤ j ∧ singularAt Θ θ β ((2 : ℝ) ^ i)⁻¹

def base (B : ℕ) : ℝ := (2 : ℝ) ^ B

/-- Index n of A corresponds to the (n+1)-st digit after the radix point. -/
def digitPoint (D B : ℕ) (A : Set ℕ) (ω : ℕ × Fin D → ℝ) : Space D :=
  WithLp.toLp 2 (fun i : Fin D =>
    ∑' n : ℕ, if n ∈ A then ω (n, i) / (base B) ^ (n + 1) else 0)

/-- Independent fair choices of 0 and b-1, ignoring the choices at inactive levels. -/
def digitLaw (D B : ℕ) (A : Set ℕ) : Measure (Space D) :=
  (Measure.infinitePi (X := fun _ : ℕ × Fin D => ℝ)
    (fun _ => ProbabilityTheory.bernoulliMeasure (0 : ℝ) (base B - 1) unitInterval.half)).map
      (digitPoint D B A)

/-- Each length-M block contained in the first N levels meets A. -/
def blocksMeet (A : Set ℕ) (M N : ℕ) : Prop :=
  ∀ a : ℕ, a + M ≤ N → ∃ n ∈ A, a ≤ n ∧ n < a + M

def K (B M : ℕ) : ℕ := M * (B + 1)

def H (D B M : ℕ) : ℕ :=
  B * (M + 3) + ⌈Real.logb 2 (2 * Real.sqrt (D : ℝ))⌉₊ + 3

def c (D : ℕ) : ℝ := -Real.logb 2 (1 - 1 / (2 : ℝ) ^ D)

def beta (D B M : ℕ) : ℝ :=
  min (((base B) ^ M)⁻¹ / (32 * Real.sqrt (D : ℝ)))
    (min (c D / (K B M : ℝ)) (1 / 2))

def prefactor (D B M : ℕ) : ℝ := (2 : ℝ) ^ (beta D B M * (H D B M : ℝ))

/-- Lemma 3.1. A finite branching estimate, with singularity tested against Θ itself. -/
theorem finite_branching_estimate (D B M j ℓ : ℕ) (hD : 0 < D)
    (hb : 32 * Real.sqrt (D : ℝ) ≤ base B) (hM : 0 < M)
    (A : Set ℕ) (hA : A.Infinite) (hblocks : blocksMeet A M (j / B))
    (Θ : Set (Space D)) (hΘ : MeasurableSet Θ) (hsub : Θ ⊆ (digitLaw D B A).support)
    (hsing : ∀ θ ∈ Θ, singularScales Θ θ (beta D B M) j ℓ) :
    digitLaw D B A Θ ≤
      ENNReal.ofReal (prefactor D B M * (2 : ℝ) ^ (-(beta D B M * (ℓ : ℝ)))) := by
  sorry

end

end PalomarR339
