module

public import Mathlib

/-!
# Capacity in Drury–Arveson Space

Statement comparison for Hexagon 2612.07285v3. The finite Gram inequality
realizes the closed balls of a scalar RKHS directly as sets of functions.
All numbered results below await proofs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace PTZ.R144

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The open unit ball, with its subspace topology. -/
abbrev Ball (V : Type*) [NormedAddCommGroup V] := {x : V // ‖x‖ < 1}

/-- The paper uses the convention linear in the first variable. -/
def pairing (x z : Ball H) : ℂ := ⟪z.val, x.val⟫_ℂ

/-- Drury–Arveson reproducing kernel. -/
def K (x z : Ball H) : ℂ := (1 - pairing x z)⁻¹

/-- Real part of the denominator. -/
def D (x z : Ball H) : ℝ := 1 - (pairing x z).re

/-- Modulus of the denominator. -/
def delta (x z : Ball H) : ℝ := ‖1 - pairing x z‖

/-- Real part kernel in the denominator notation of the paper. -/
def R (x z : Ball H) : ℝ := D x z / (delta x z) ^ 2

/-- The same real kernel acting on complex coefficients. -/
def RC (x z : Ball H) : ℂ := R x z

/-- Quadratic form on any finite tuple, with repetitions permitted. -/
def gram (k : Ball H → Ball H → ℂ) {n : ℕ} (x : Fin n → Ball H) (c : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (c i) * k (x i) (x j) * c j

/-- Positive definiteness in the non-strict sense for complex coefficients. -/
def positiveDefinite (k : Ball H → Ball H → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ball H) (c : Fin n → ℂ),
    (gram k x c).im = 0 ∧ 0 ≤ (gram k x c).re

/-- Closed ball of squared radius b, by duality against the span of kernel sections. -/
def normSqLE (k : Ball H → Ball H → ℂ) (f : Ball H → ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ (n : ℕ) (x : Fin n → Ball H) (c : Fin n → ℂ),
    ‖∑ i, conj (c i) * f (x i)‖ ^ 2 ≤ b * (gram k x c).re

/-- Membership in the RKHS with exact squared norm b. -/
def normSqIs (k : Ball H → Ball H → ℂ) (f : Ball H → ℂ) (b : ℝ) : Prop :=
  IsLeast {a : ℝ | normSqLE k f a} b

variable [MeasurableSpace H] [BorelSpace H]

/-- Squared evaluation embedding norm, with infinity allowed. -/
def embeddingSq (k : Ball H → Ball H → ℂ) (μ : Measure (Ball H)) : ℝ≥0∞ :=
  ⨆ (f : Ball H → ℂ) (_ : normSqLE k f 1), ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ

/-- Borel probability carried by E. -/
def probOn (E : Set (Ball H)) (σ : Measure (Ball H)) : Prop :=
  σ univ = 1 ∧ σ Eᶜ = 0

/-- Potential of a compactly supported finite measure. -/
def potential (muEq : Measure (Ball H)) (x : Ball H) : ℝ :=
  ∫ z, R x z ∂muEq

/-- Energy for the real part kernel. -/
def energy (σ : Measure (Ball H)) : ℝ := ∫ x, potential σ x ∂σ

/-- Energy minimality among probabilities on E. -/
def minimizes (E : Set (Ball H)) (σ : Measure (Ball H)) : Prop :=
  probOn E σ ∧ ∀ τ, probOn E τ → energy σ ≤ energy τ

/-- Reciprocal of the infimal energy on nonempty compact sets and zero on the empty set. -/
def capacity (E : Set (Ball H)) : ℝ := by
  classical
  exact if E.Nonempty then (sInf {a : ℝ | ∃ σ, probOn E σ ∧ energy σ = a})⁻¹ else 0

/-- Optimal compact-set testing constant Bμ. -/
def testing (μ : Measure (Ball H)) : ℝ≥0∞ :=
  ⨆ (E : Set (Ball H)) (_ : IsCompact E) (_ : E.Nonempty),
    μ E / ENNReal.ofReal (capacity E)

/-- Complex integration using the bilinear pairing given by complex multiplication. -/
def complexIntegral (ν : VectorMeasure (Ball H) ℂ) (f : Ball H → ℂ) : ℂ :=
  ν.integral f (ContinuousLinearMap.mul ℝ ℂ)

/-- Pointwise realization of the integral of kernel sections. -/
def sectionIntegral (k : Ball H → Ball H → ℂ) (ν : VectorMeasure (Ball H) ℂ)
    (x : Ball H) : ℂ := complexIntegral ν (k x)

/-- The outer integral is against the conjugate measure, via conjugating twice. -/
def complexEnergy (k : Ball H → Ball H → ℂ) (ν : VectorMeasure (Ball H) ℂ) : ℂ :=
  conj (complexIntegral ν (fun x => conj (sectionIntegral k ν x)))

/-- Kernel-integral identity including membership and reality of the complex double integral. -/
def integralIdentity (k : Ball H → Ball H → ℂ) (ν : VectorMeasure (Ball H) ℂ) : Prop :=
  ∃ b : ℝ, normSqIs k (sectionIntegral k ν) b ∧ complexEnergy k ν = (b : ℂ)

/-- Equilibrium measure associated to a minimizing probability. -/
def equilibrium (E : Set (Ball H)) (σ : Measure (Ball H)) : Measure (Ball H) :=
  ENNReal.ofReal (capacity E) • σ

/-- Topological support relative to the open ball. -/
def supportSet (μ : Measure (Ball H)) : Set (Ball H) :=
  {x | ∀ U : Set (Ball H), IsOpen U → x ∈ U → 0 < μ U}

variable [hcomplete : CompleteSpace H] [hsep : TopologicalSpace.SeparableSpace H]
include hcomplete hsep

/-- Theorem 1.1. Dimension-independent two-sided estimate including unbounded embeddings. -/
theorem theorem_1_1 (μ : Measure (Ball H)) [IsFiniteMeasure μ] :
    testing μ ≤ embeddingSq K μ ∧ embeddingSq K μ ≤ 17286 * testing μ := by
  sorry

/-- Lemma 2.1. Positivity and the comparison of the two complex RKHS embeddings. -/
theorem lemma_2_1 (μ : Measure (Ball H)) [IsFiniteMeasure μ] :
    positiveDefinite (RC (H := H)) ∧
    (∀ x z : Ball H, 1 / 2 ≤ R x z) ∧
    embeddingSq RC μ ≤ embeddingSq K μ ∧ embeddingSq K μ ≤ 2 * embeddingSq RC μ := by
  sorry

/-- Lemma 2.2. Minimum, bounds, finite approximation and both integral formulas. -/
theorem lemma_2_2 (E : Set (Ball H)) (hE : IsCompact E) (hne : E.Nonempty) :
    (∃ σ, minimizes E σ ∧ capacity E = (energy σ)⁻¹) ∧
    0 < capacity E ∧ capacity E ≤ 2 ∧
    (∀ σ, probOn E σ → ∀ ε : ℝ, 0 < ε →
      ∃ τ, probOn E τ ∧ (∃ S : Set (Ball H), S.Finite ∧ S ⊆ E ∧ τ Sᶜ = 0) ∧
        |energy τ - energy σ| < ε) ∧
    (∀ ν : VectorMeasure (Ball H) ℂ, ν.variation univ < ⊤ → ν.variation Eᶜ = 0 →
      integralIdentity RC ν ∧ integralIdentity K ν) := by
  sorry

/-- Lemma 3.1. Both denominator comparisons on the open ball. -/
theorem lemma_3_1 (a b c : Ball H) :
    D a c ≤ 2 * (D a b + D b c) ∧ delta a c ≤ 3 * (delta a b + delta b c) := by
  sorry

/-- Lemma 3.2. The box is defined by a strict inequality, with arbitrary positive scale. -/
theorem lemma_3_2 (muEq : Measure (Ball H)) [IsFiniteMeasure muEq]
    (F : Set (Ball H)) (hF : IsCompact F) (hsupp : muEq Fᶜ = 0)
    (hU : ∀ x ∈ F, potential muEq x ≤ 1) (x : Ball H) (s : ℝ) (hs : 0 < s) :
    muEq {z | delta x z < s} ≤ ENNReal.ofReal (81 * s) := by
  sorry

/-- Proposition 3.3. The weak maximum principle also applies to an empty support. -/
theorem proposition_3_3 (muEq : Measure (Ball H)) [IsFiniteMeasure muEq]
    (F : Set (Ball H)) (hF : IsCompact F) (hsupp : muEq Fᶜ = 0)
    (hU : ∀ x ∈ F, potential muEq x ≤ 1) :
    ∀ x : Ball H, potential muEq x ≤ 1440 := by
  sorry

/-- Lemma 4.1. All five conclusions for any minimizing probability. -/
theorem lemma_4_1 (E : Set (Ball H)) (hE : IsCompact E) (hne : E.Nonempty)
    (σ : Measure (Ball H)) (hσ : minimizes E σ) :
    let muEq := equilibrium E σ
    let U := potential muEq
    muEq E = ENNReal.ofReal (capacity E) ∧
    normSqIs RC (fun x => (U x : ℂ)) (capacity E) ∧
    (∀ x ∈ E, 1 ≤ U x) ∧ (∀ x ∈ supportSet muEq, U x = 1) ∧
    (∀ x, U x ≤ 1440) := by
  sorry

/-- Proposition 5.1. The dyadic family is any finite subset of the integers. -/
theorem proposition_5_1 (f : Ball H → ℂ) (b : ℝ) (hf : normSqIs RC f b)
    (J : Finset ℤ) (F : ℤ → Set (Ball H)) (hF : ∀ j ∈ J, IsCompact (F j))
    (hlevel : ∀ j ∈ J, ∀ x ∈ F j, (2 : ℝ) ^ j ≤ ‖f x‖) :
    (∑ j ∈ J, (4 : ℝ) ^ j * capacity (F j)) ≤ 2881 * b := by
  sorry

end PTZ.R144
