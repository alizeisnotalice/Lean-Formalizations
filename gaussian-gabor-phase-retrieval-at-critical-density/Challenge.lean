module

public import Mathlib

/-!
# Gaussian Gabor phase retrieval at critical density

The four numbered results in Peng, Tang and Zheng, Hexagon 2612.07571v1.
The half-open unit square represents the torus with its probability measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate Topology

namespace PalomarR366

/-- Complex signals on the real line, modulo almost everywhere equality. -/
abbrev Signal := Lp ℂ 2 (volume : Measure ℝ)

/-- The planar lattice point indexed by a pair of integers in the basis a,b. -/
def latticePoint (a b : ℝ × ℝ) (k : ℤ × ℤ) : ℝ × ℝ :=
  ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * b.1, (k.1 : ℝ) * a.2 + (k.2 : ℝ) * b.2)

/-- Fundamental cell area, allowing either orientation. -/
def covolume (a b : ℝ × ℝ) : ℝ :=
  |a.1 * b.2 - a.2 * b.1|

/-- The character with positive two-pi phase. -/
def wave (s : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * s) * Complex.I)

/-- The normalized real Gaussian window. -/
def window (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * t ^ 2)

/-- Gaussian Gabor sample with the signal in the linear argument. -/
def sample (f : Signal) (z : ℝ × ℝ) : ℂ :=
  ∫ t : ℝ, f t * conj (wave (z.2 * t) * (window (t - z.1) : ℂ))

/-- Uniqueness up to phase against every competitor in the same space. -/
def uniquenessSet {H J : Type*} [SMul ℂ H] (T : H → J → ℂ) : Set H :=
  {f | ∀ h : H, (∀ j : J, ‖T h j‖ = ‖T f j‖) → ∃ ω : ℂ, ‖ω‖ = 1 ∧ h = ω • f}

/-- The uniqueness set for all samples on the lattice with basis a,b. -/
def uniqueSignals (a b : ℝ × ℝ) : Set Signal :=
  uniquenessSet (fun f k => sample f (latticePoint a b k))

/-- One magnitude is the convergent sum of all other magnitudes. -/
def hasDominantSample (a b : ℝ × ℝ) (f : Signal) : Prop :=
  ∃ j : ℤ × ℤ, HasSum
    (fun k : {k : ℤ × ℤ // k ≠ j} => ‖sample f (latticePoint a b k.val)‖)
    ‖sample f (latticePoint a b j)‖

/-- Theorem 1.1. The full lattice trichotomy, including the topology of the
uniqueness set and the exact equality criterion at covolume one. -/
theorem latticeTrichotomy (a b : ℝ × ℝ) (hfull : 0 < covolume a b) :
    (covolume a b < 1 →
      Dense (uniqueSignals a b) ∧ IsGδ (uniqueSignals a b) ∧
      Dense (uniqueSignals a b)ᶜ ∧ IsMeagre (uniqueSignals a b)ᶜ) ∧
    (covolume a b = 1 →
      IsClosed (uniqueSignals a b) ∧ IsNowhereDense (uniqueSignals a b) ∧
      (∃ f ∈ uniqueSignals a b, f ≠ 0) ∧ (0 : Signal) ∈ uniqueSignals a b ∧
      ∀ f : Signal, f ≠ 0 → (f ∈ uniqueSignals a b ↔ hasDominantSample a b f)) ∧
    (1 < covolume a b → uniqueSignals a b = ∅) := by
  sorry

/-- Lemma 2.1. A bounded linear measurement map bounded below on a separable
complex Hilbert space has a G-delta set of phase-unique vectors. -/
theorem frameUniquenessGdelta {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [Countable J] (T : H →L[ℂ] lp (fun _ : J => ℂ) 2)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∀ f : H, c * ‖f‖ ≤ ‖T f‖) :
    IsGδ (uniquenessSet (fun (f : H) (j : J) => T f j)) := by
  sorry

/-- Representatives of the flat unit torus. -/
def cell : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1

/-- The flat torus distance to the center on the chosen cell. -/
def centerDistance (z : ℝ × ℝ) : ℝ :=
  Real.sqrt ((z.1 - 1 / 2) ^ 2 + (z.2 - 1 / 2) ^ 2)

/-- The k-th Zak summand of the transformed Gaussian window. -/
def zakTerm (γ C : ℂ) (z : ℝ × ℝ) (k : ℤ) : ℂ :=
  C * Complex.exp (-(Real.pi : ℂ) * γ * ((z.1 - (k : ℝ) : ℝ) : ℂ) ^ 2) *
    wave ((k : ℝ) * z.2)

/-- Lemma 3.1. The Zak modulus is comparable to the distance to the central
zero, uniformly in the nonzero complex amplitude and with constants depending on γ. -/
theorem zakSimpleZero (γ : ℂ) (hγ : 0 < γ.re) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ C : ℂ, C ≠ 0 → ∀ z ∈ cell,
      Summable (zakTerm γ C z) ∧
      a * ‖C‖ * centerDistance z ≤ ‖∑' k : ℤ, zakTerm γ C z k‖ ∧
      ‖∑' k : ℤ, zakTerm γ C z k‖ ≤ b * ‖C‖ * centerDistance z := by
  sorry

/-- The torus distance to the origin on the half-open cell. -/
def originDistance (z : ℝ × ℝ) : ℝ :=
  Real.sqrt ((min z.1 (1 - z.1)) ^ 2 + (min z.2 (1 - z.2)) ^ 2)

/-- Membership in the weighted range R of equation (3.1), with a null-point
value for division at the origin. -/
def inRange (h : ℝ × ℝ → ℂ) : Prop :=
  MemLp h 2 (volume.restrict cell) ∧
    MemLp (fun z => h z / (originDistance z : ℂ)) 2 (volume.restrict cell)

/-- Fourier coefficient with the negative two-pi phase and unit cell volume. -/
def coefficient (h : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  ∫ z in cell, h z * wave (-((k.1 : ℝ) * z.1 + (k.2 : ℝ) * z.2))

/-- A Fourier coefficient multiplied by the heat weight at time t. -/
def heatTerm (h : ℝ × ℝ → ℂ) (t : ℝ) (k : ℤ × ℤ) : ℂ :=
  (Real.exp (-4 * Real.pi ^ 2 * t * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) : ℂ) *
    coefficient h k

/-- Lemma 4.1. The absolutely convergent heat sums of every element of R
tend to zero from positive times, without an unweighted summability hypothesis. -/
theorem heatBoundary (h : ℝ × ℝ → ℂ) (hh : inRange h) :
    (∀ t : ℝ, 0 < t → Summable (fun k => ‖heatTerm h t k‖)) ∧
    Tendsto (fun t => ∑' k : ℤ × ℤ, heatTerm h t k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

end PalomarR366
