module

public import Mathlib

/-! # Sharp Rescaling Constants for Rank-One Operators

Comparison targets for Hexagon 2612.07580v1. In the paper's convention the first
argument of a pairing is linear, so ⟨x,ψ⟩ in the paper is inner 𝕜 ψ x in Lean. -/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate Classical

namespace PalomarR369

variable {𝕜 : Type} [RCLike 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable {ι : Type*}

/-- Upper Bessel bound as a squared analysis norm, allowing infinity. -/
def bessel (𝕜 : Type) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (f : ι → H) : ℝ≥0∞ :=
  ⨆ x : H, ⨆ (_ : ‖x‖ = 1), ∑' i, ENNReal.ofReal (‖inner 𝕜 (f i) x‖ ^ 2)

/-- The unconditional norm C evaluated on pairs of unit vectors. -/
def unconditional (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F) : ℝ≥0∞ :=
  ⨆ x : E, ⨆ (_ : ‖x‖ = 1), ⨆ y : F, ⨆ (_ : ‖y‖ = 1),
    ∑' i, ENNReal.ofReal (‖m i‖ * ‖inner 𝕜 (ψ i) x‖ * ‖inner 𝕜 (φ i) y‖)

/-- Infimum B over factorizations, including all indices with vanishing vectors or symbols. -/
def balance (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F) : ℝ≥0∞ :=
  ⨅ α : ι → 𝕜, ⨅ β : ι → 𝕜, ⨅ (_ : ∀ i, α i * conj (β i) = m i),
    max (bessel 𝕜 (fun i => α i • φ i)) (bessel 𝕜 (fun i => β i • ψ i))

/-- Mean absolute first coordinate of a uniform unit vector, by the radial formulas in §3. -/
def sphereMean (𝕜 : Type) [RCLike 𝕜] (d : ℕ) : ℝ :=
  if (RCLike.I : 𝕜) = 0 then
    Real.sqrt (2 / Real.pi) / (Real.sqrt 2 *
      Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2))
  else (Real.sqrt Real.pi / 2) / (Real.Gamma ((d : ℝ) + 1 / 2) / Real.Gamma d)

/-- The proposed finite-dimensional constant. -/
def fixedConstant (𝕜 : Type) [RCLike 𝕜] (p q : ℕ) : ℝ :=
  1 / (Real.sqrt ((p : ℝ) * q) * sphereMean 𝕜 p * sphereMean 𝕜 q)

/-- The proposed dimension-independent constant, distinguished by the scalar field. -/
def universalConstant (𝕜 : Type) [RCLike 𝕜] : ℝ :=
  if (RCLike.I : 𝕜) = 0 then Real.pi / 2 else 4 / Real.pi

/-- No dimension restriction for none, or the specified positive finite dimensions for some. -/
def dimensions (𝕜 : Type) [RCLike 𝕜] (E F : Type) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (dims : Option (ℕ × ℕ)) : Prop :=
  match dims with
  | none => True
  | some (p,q) => FiniteDimensional 𝕜 E ∧ FiniteDimensional 𝕜 F ∧
      Module.finrank 𝕜 E = p ∧ Module.finrank 𝕜 F = q

/-- Uniform rescaling inequality on the indicated class of Hilbert spaces and families. -/
def bound (𝕜 : Type) [RCLike 𝕜] (dims : Option (ℕ × ℕ))
    (indexClass : Type → Prop) (K : ℝ) : Prop :=
  ∀ (H₁ H₂ : Type) [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂],
    dimensions 𝕜 H₁ H₂ dims →
    ∀ (I : Type), indexClass I → ∀ (m : I → 𝕜) (ψ : I → H₁) (φ : I → H₂),
      unconditional m ψ φ < ⊤ →
      balance m ψ φ ≤ ENNReal.ofReal K * unconditional m ψ φ

/-- The same least constant for all countable families and for finite tests alone. -/
def optimal (𝕜 : Type) [RCLike 𝕜] (dims : Option (ℕ × ℕ)) (K : ℝ) : Prop :=
  IsLeast {L : ℝ | 0 ≤ L ∧ bound 𝕜 dims Countable L} K ∧
  IsLeast {L : ℝ | 0 ≤ L ∧ bound 𝕜 dims Finite L} K

/-- Theorem 1.1. Sharp constants over both fields in fixed and arbitrary dimensions. -/
theorem theorem_1_1 (𝕜 : Type) [RCLike 𝕜] :
    (∀ p q : ℕ, 0 < p → 0 < q →
      optimal 𝕜 (some (p,q)) (fixedConstant 𝕜 p q)) ∧
    optimal 𝕜 none (universalConstant 𝕜) := by sorry

/-- Convex hull of the squared coordinate tests on the unit sphere. -/
def tests (𝕜 : Type) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (f : ι → H) : Set (ι → ℝ) :=
  convexHull ℝ {u | ∃ x : H, ‖x‖ = 1 ∧ ∀ i, u i = ‖inner 𝕜 (f i) x‖ ^ 2}

/-- Lemma 2.1. For finite active families the dual cost is an attained maximum. -/
theorem lemma_2_1 [Fintype ι] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    [Nontrivial E] [Nontrivial F] (m : ι → 𝕜) (ψ : ι → E) (φ : ι → F)
    (hactive : ∀ i, m i ≠ 0 ∧ ψ i ≠ 0 ∧ φ i ≠ 0) :
    IsGreatest {b : ℝ≥0∞ | ∃ u ∈ tests 𝕜 φ, ∃ v ∈ tests 𝕜 ψ,
      b = ENNReal.ofReal (∑ i, ‖m i‖ * Real.sqrt (u i * v i))} (balance m ψ φ) := by sorry

/-- Matrix unit ball in the Euclidean operator norm. -/
def contraction {l : ℕ} (A : Matrix (Fin l) (Fin l) ℂ) : Prop :=
  ∀ z : Fin l → ℂ, (∑ i, ‖∑ j, A i j * z j‖ ^ 2) ≤ ∑ j, ‖z j‖ ^ 2

/-- Completely bounded norm tested by all matrix contractions and amplified unit vectors. -/
def cbNorm {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [Fintype ι]
    (m : ι → ℂ) (ψ : ι → H₁) (φ : ι → H₂) : ℝ≥0∞ :=
  ⨆ l : ℕ, ⨆ (_ : 0 < l), ⨆ A : ι → Matrix (Fin l) (Fin l) ℂ,
    ⨆ (_ : ∀ n, contraction (A n)),
    ⨆ X : Fin l → H₁, ⨆ (_ : (∑ j, ‖X j‖ ^ 2) = 1),
    ⨆ Y : Fin l → H₂, ⨆ (_ : (∑ i, ‖Y i‖ ^ 2) = 1),
    ENNReal.ofReal ‖∑ n, m n * ∑ i, (∑ j, A n i j * inner ℂ (ψ n) (X j)) *
      conj (inner ℂ (φ n) (Y i))‖

/-- Proposition 4.1. The finite complex multiplier map has cb norm exactly B. -/
theorem proposition_4_1 {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [Fintype ι] (m : ι → ℂ) (ψ : ι → H₁) (φ : ι → H₂) :
    cbNorm m ψ φ = balance m ψ φ := by sorry

end PalomarR369
