module

public import Mathlib

/-!
# Divergent logarithmic corrections and two-generator ideals in H-infinity

Independent comparison statements for Hexagon 2612.07746v1.
The scalar disk, radial rows and independent output blocks have separate targets.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace PTZ.R427

/-- The open complex unit disc. -/
def disc : Set ℂ := {z | ‖z‖ < 1}

/-- A bounded analytic function on the disc, using the norm of its actual codomain. -/
def boundedAnalytic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : ℂ → V) : Prop :=
  DifferentiableOn ℂ f disc ∧ ∃ B : ℝ, ∀ z ∈ disc, ‖f z‖ ≤ B

/-- Bounded nonnegative nonincreasing profiles, with only their nonnegative arguments used. -/
def profile (ψ : ℝ → ℝ) : Prop :=
  AntitoneOn ψ (Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ ψ t) ∧
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ψ t ≤ M

/-- The divergent integral in Treil's conjecture. -/
def divergent (ψ : ℝ → ℝ) : Prop :=
  (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (ψ t) ∂volume) = ⊤

/-- The scalar majorant Φ with the specified value at zero. -/
def phi (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s = 0 then 0 else s ^ 2 * ψ (Real.log ((s ^ 2)⁻¹))

/-- Pointwise Euclidean norm of a two-generator row. -/
def pairNorm (F₁ F₂ : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.sqrt (‖F₁ z‖ ^ 2 + ‖F₂ z‖ ^ 2)

/-- Theorem 1.1. One pair without a common zero defeats all bounded analytic solutions. -/
theorem theorem_1_1 (ψ : ℝ → ℝ) (hψ : profile ψ) (hdiv : divergent ψ) :
    ∃ F₁ F₂ τ : ℂ → ℂ, boundedAnalytic F₁ ∧ boundedAnalytic F₂ ∧ boundedAnalytic τ ∧
      (∀ z ∈ disc, pairNorm F₁ F₂ z ≤ 1 ∧ ‖τ z‖ ≤ phi ψ (pairNorm F₁ F₂ z) ∧
        (F₁ z ≠ 0 ∨ F₂ z ≠ 0)) ∧
      ¬ ∃ g₁ g₂ : ℂ → ℂ, boundedAnalytic g₁ ∧ boundedAnalytic g₂ ∧
        ∀ z ∈ disc, F₁ z * g₁ z + F₂ z * g₂ z = τ z := by
  sorry

/-- Fixed spacing L of the finite alternating templates. -/
def L : ℕ := 100

/-- Frequencies of the template, ending with the constant monomial. -/
def frequency (N R i : ℕ) : ℕ := if i < N then L * R ^ (N - 1 - i) else 0

/-- Positive coefficient of the i-th monomial. -/
def coeff (i : ℕ) : ℝ := Real.exp (-((L : ℝ) * i) / 2)

/-- Individual term of the unnormalized finite pair. -/
def term (N R i : ℕ) (z : ℂ) : ℂ := (coeff i : ℂ) * z ^ frequency N R i

/-- Even (parity zero) and odd (parity one) polynomials including index N. -/
def polynomial (N R parity : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (N + 1), if i % 2 = parity then term N R i z else 0

/-- Component of the normalized template pair. -/
def generator (N R parity : ℕ) (z : ℂ) : ℂ :=
  polynomial N R parity z / polynomial N R parity 1 / (Real.sqrt 2 : ℂ)

/-- Sample bᵢ of the logarithmic correction, also used at i = N for b*. -/
def sample (ψ : ℝ → ℝ) (i : ℕ) : ℝ := ψ (((i : ℝ) + 3) * L)

/-- Error parameter σ_N. The subtraction in its exponent takes place in the reals. -/
def sigma (N R : ℕ) : ℝ := N * Real.exp (((N : ℝ) - R + 1) * L / 2)

/-- Frequency separation required by equation (2.2). -/
def separated (ψ : ℝ → ℝ) (N R : ℕ) : Prop :=
  sigma N R ≤ (1 / 1000000 : ℝ) * Real.exp (-(L : ℝ) / 2) * sample ψ N / (1 + ψ 0)

/-- Variable target, written in monomials to implement the polynomial value at zero. -/
def target (ψ : ℝ → ℝ) (N R : ℕ) (z : ℂ) : ℂ :=
  (1 / 10000 : ℂ) * ∑ i ∈ Finset.range N,
    if 2 ≤ i ∧ i % 2 = 0 then
      ((sample ψ i * coeff i * coeff (i + 1) : ℝ) : ℂ) *
        z ^ (frequency N R i + frequency N R (i + 1) - 1)
    else 0

/-- Lemma 3.1. Uniform pointwise slack on the full closed disc for every admissible template. -/
theorem lemma_3_1 (ψ : ℝ → ℝ) (hψ : profile ψ) (N R : ℕ)
    (hodd : Odd N) (hN : 3 ≤ N) (hR : 100 ≤ R) (hsep : separated ψ N R) :
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖target ψ N R z‖ ≤ (1 / 4 : ℝ) *
        phi ψ (pairNorm (generator N R 0) (generator N R 1) z / 2) := by
  sorry

/-- A contractive analytic row whose operator norm depends only on the radius. -/
def radialRow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : ℂ → E →L[ℂ] ℂ) : Prop :=
  DifferentiableOn ℂ F disc ∧ (∀ z ∈ disc, ‖F z‖ ≤ 1) ∧
    ∀ z ∈ disc, ∀ w ∈ disc, ‖z‖ = ‖w‖ → ‖F z‖ = ‖F w‖

/-- A uniform bound C for the power q over all radial rows on a given Hilbert space. -/
def radialEstimate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q C : ℝ) : Prop :=
  ∀ (F : ℂ → E →L[ℂ] ℂ) (τ : ℂ → ℂ), radialRow F → DifferentiableOn ℂ τ disc →
    (∀ z ∈ disc, ‖τ z‖ ≤ ‖F z‖ ^ q) →
    ∃ G : ℂ → E, DifferentiableOn ℂ G disc ∧ ∀ z ∈ disc, F z (G z) = τ z ∧ ‖G z‖ ≤ C

/-- Two-dimensional Hilbert space for the monomial examples. -/
abbrev Pair := EuclideanSpace ℂ (Fin 2)

/-- Theorem 6.1. Uniform constant twenty from power two onward, and sharpness already
in dimension two. Failure of a uniform estimate is quantified over all proposed bounds. -/
theorem theorem_6_1 :
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E], ∀ q : ℝ, 2 ≤ q → radialEstimate E q 20) ∧
    (∀ q : ℝ, 0 < q → q < 2 → ∀ C : ℝ, 0 < C → ¬ radialEstimate Pair q C) := by
  sorry

/-- The Hilbert output with orthogonal scalar coordinates indexed by I. -/
abbrev Output (I : Type*) := lp (fun _ : I => ℂ) 2

/-- The input for a sum of two-monomial blocks. -/
abbrev Pairs (I : Type*) := lp (fun _ : I => Pair) 2

/-- Row hypotheses for the independent-block theorem, including the radial power series. -/
def independentRows {I : Type*} {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (F : ∀ i, ℂ → E i →L[ℂ] ℂ) : Prop :=
  ∀ i, radialRow (F i) ∧ ∃ w : ℕ → ℝ, (∀ j, 0 ≤ w j) ∧ Summable w ∧
    (∑' j, w j) ≤ 1 ∧ ∀ z ∈ disc, ‖F i z‖ ^ 2 = ∑' j, w j * ‖z‖ ^ (2 * j)

/-- The full quadratic-form order for TT* against a nonnegative diagonal.
Testing also in the domain variable recovers the squared norm of T* v. -/
def matrixOrder {I : Type*} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (T : U →L[ℂ] Output I) (D : I → ℝ) : Prop :=
  ∀ (u : U) (v : Output I),
    ‖⟪v, T u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * ∑' i, D i * ‖v i‖ ^ 2

/-- The rank-one case of the full order, for a target column. -/
def columnOrder {I : Type*} (τ : Output I) (D : I → ℝ) : Prop :=
  ∀ v : Output I, ‖⟪v, τ⟫_ℂ‖ ^ 2 ≤ ∑' i, D i * ‖v i‖ ^ 2

/-- Independent-row factorization estimate with the actual Hilbert direct sum as codomain. -/
def blockEstimate {I : Type*} {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (F : ∀ i, ℂ → E i →L[ℂ] ℂ) (p B : ℝ)
    (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U] : Prop :=
  ∀ τ : ℂ → U →L[ℂ] Output I, DifferentiableOn ℂ τ disc →
    (∀ z ∈ disc, matrixOrder (τ z) (fun i => (‖F i z‖ ^ 2 : ℝ) ^ p)) →
    ∃ G : ℂ → U →L[ℂ] lp E 2, DifferentiableOn ℂ G disc ∧
      ∀ z ∈ disc, ‖G z‖ ≤ B ∧ ∀ (u : U) (i : I), F i z (G z u i) = τ z u i

/-- Growth of the optimal constant in the number of independent outputs. -/
def growth (p : ℝ) (m : ℕ) : ℝ := (m : ℝ) ^ (1 / (2 * (p - 1)))

/-- Normalized two-monomial row applied to one Hilbert block. -/
def mono (δ : ℝ) (N : ℕ) (z : ℂ) (v : Pair) : ℂ :=
  ((δ : ℂ) * v 0 + z ^ N * v 1) / (Real.sqrt (1 + δ ^ 2) : ℂ)

/-- Squared row norm, the corresponding diagonal entry of FF*. -/
def diagonal (δ : ℝ) (N : ℕ) (z : ℂ) : ℝ :=
  (δ ^ 2 + ‖z‖ ^ (2 * N)) / (1 + δ ^ 2)

/-- Sharp lower estimate with scalar domain and two monomials in each output row. -/
def sharpBlocks (p c : ℝ) (m : ℕ) : Prop :=
  ∃ (δ : ℝ) (N : Fin m → ℕ) (τ : ℂ → Output (Fin m)),
    0 < δ ∧ δ ≤ 1 ∧ (∀ i, 2 ≤ N i) ∧ boundedAnalytic τ ∧
    (∀ z ∈ disc, columnOrder (τ z) (fun i => diagonal δ (N i) z ^ p)) ∧
    ∀ (G : ℂ → Pairs (Fin m)) (B : ℝ), DifferentiableOn ℂ G disc →
      (∀ z ∈ disc, ∀ i, mono δ (N i) z (G z i) = τ z i) →
      (∀ z ∈ disc, ‖G z‖ ≤ B) → c * growth p m ≤ B

/-- Theorem 7.1. Both uniform constants depend only on p. The common-profile clause
allows any Hilbert output multiplicity, including an infinite index set. -/
theorem theorem_7_1 (p : ℝ) (hp : 2 ≤ p) :
    (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ∀ (E : Fin m → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
        [∀ i, CompleteSpace (E i)] (F : ∀ i, ℂ → E i →L[ℂ] ℂ),
        independentRows F →
        ∀ (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U],
          blockEstimate F p (C * growth p m) U) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → sharpBlocks p c m) ∧
    (∀ (I : Type*) (E : I → Type*) [∀ i, NormedAddCommGroup (E i)]
      [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
      (F : ∀ i, ℂ → E i →L[ℂ] ℂ), independentRows F →
      (∀ i j, ∀ z ∈ disc, ‖F i z‖ ^ 2 = ‖F j z‖ ^ 2) →
      ∀ (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U],
        blockEstimate F p 20 U) := by
  sorry

/-- The analytic H² condition on a column, with normalized angular Lebesgue measure. -/
def inHardyTwo (G : ℂ → Pairs ℕ) : Prop :=
  DifferentiableOn ℂ G disc ∧
    (⨆ (r : ℝ) (_ : 0 < r) (_ : r < 1),
      ∫⁻ t in Ico (0 : ℝ) 1, ENNReal.ofReal
        (‖G ((r : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))‖ ^ 2)
        ∂volume) < ⊤

/-- The diagonal functional calculus for the infinite-output inequality. -/
def correctedSquare (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x * ψ (Real.log x⁻¹)) ^ 2

/-- Proposition 7.2. For every strictly positive monotone profile, including integrable
ones, the infinite block equation can fail even for analytic H² solutions. -/
theorem proposition_7_2 (ψ : ℝ → ℝ) (hψ : profile ψ)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < ψ t) :
    ∃ (δ : ℕ → ℝ) (N : ℕ → ℕ) (F : ℂ → Pairs ℕ →L[ℂ] Output ℕ) (τ : ℂ → Output ℕ),
      (∀ i, 0 < δ i ∧ δ i < 1 ∧ 2 ≤ N i) ∧ boundedAnalytic F ∧ boundedAnalytic τ ∧
      (∀ z ∈ disc, ‖F z‖ ≤ 1 ∧ ∀ (v : Pairs ℕ) (i : ℕ),
        F z v i = mono (δ i) (N i) z (v i)) ∧
      (∀ z ∈ disc, columnOrder (τ z)
        (fun i => correctedSquare ψ (diagonal (δ i) (N i) z))) ∧
      ¬ ∃ G : ℂ → Pairs ℕ, inHardyTwo G ∧ ∀ z ∈ disc, F z (G z) = τ z := by
  sorry

end PTZ.R427
