module

public import Mathlib

/-!
# Critical growth in orthonormal Strichartz estimates on the line

The statements of Peng, Tang and Zheng, Hexagon 2612.07573v1.
The Fourier transform here uses ordinary frequency, so the symbol of the
second derivative is minus four pi squared times the frequency squared.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal ComplexConjugate

namespace PalomarR367

/-- The complex Hilbert space of initial data on the real line. -/
abbrev Signal := Lp ℂ 2 (volume : Measure ℝ)

/-- The unimodular symbol for the free Schrödinger evolution at time t. -/
def phase (t ξ : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (-4 * Real.pi ^ 2 * t * ξ ^ 2) * Complex.I)

/-- Free evolution exp(it ∂²) on all of L², using the Plancherel transform. -/
def evolve (t : ℝ) (f : Signal) : Signal :=
  let g : Signal := 𝓕 f
  let u : ℝ → ℂ := fun ξ => phase t ξ * g ξ
  have hc : Continuous (phase t) :=
    ((Complex.continuous_ofReal.comp ((continuous_id.pow 2).const_mul (-4 * Real.pi ^ 2 * t))).mul
      continuous_const).cexp
  have hu : MemLp u 2 (volume : Measure ℝ) :=
    (Lp.memLp g).of_le (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (Filter.Eventually.of_forall (fun ξ => le_of_eq
        ((norm_mul (phase t ξ) (g ξ)).trans
          ((congrArg (fun c : ℝ => c * ‖g ξ‖)
            (Complex.norm_exp_ofReal_mul_I (-4 * Real.pi ^ 2 * t * ξ ^ 2))).trans
            (one_mul ‖g ξ‖)))))
  𝓕⁻ (hu.toLp u)

/-- Density for a finite family and arbitrary complex coefficients. -/
def density {N : ℕ} (f : Fin N → Signal) (a : Fin N → ℂ) (t x : ℝ) : ℂ :=
  ∑ j, a j * ((‖evolve t (f j) x‖ ^ 2 : ℝ) : ℂ)

/-- Space essential supremum at each time followed by the extended L² time norm. -/
def mixedNorm {N : ℕ} (f : Fin N → Signal) (a : Fin N → ℂ) : ℝ≥0∞ :=
  (∫⁻ t : ℝ, (eLpNormEssSup (density f a t) volume) ^ 2) ^ (1 / 2 : ℝ)

/-- The finite coefficient norm at exponent β. -/
def coeffNorm {N : ℕ} (β : ℝ) (a : Fin N → ℂ) : ℝ :=
  (∑ j, ‖a j‖ ^ β) ^ (1 / β)

/-- The sharp constant at fixed length, by homogeneity on the coefficient unit ball. -/
def best (β : ℝ) (N : ℕ) : ℝ≥0∞ :=
  sSup {r | ∃ (f : Fin N → Signal) (a : Fin N → ℂ),
    Orthonormal ℂ f ∧ coeffNorm β a ≤ 1 ∧ r = mixedNorm f a}

/-- The supremum of the sharp constants over all positive lengths. -/
def allLengths (β : ℝ) : ℝ≥0∞ := ⨆ N : ℕ, best β (N + 1)

/-- Two-sided comparison at scale s with positive constants supplied by the theorem. -/
def comparable (c C : ℝ) (r : ℝ≥0∞) (s : ℝ) : Prop :=
  ENNReal.ofReal (c * s) ≤ r ∧ r ≤ ENNReal.ofReal (C * s)

/-- The minimum scale, explicitly omitting the infinite entry when β equals two. -/
def growth (β : ℝ) (N : ℕ) : ℝ :=
  let L := Real.sqrt (Real.log (1 + (N : ℝ)))
  if β = 2 then L else min L (1 / Real.sqrt (2 - β))

/-- Theorem 1.1. Uniform finite-length growth, sharp blow-up over all lengths,
and the bounded lower range stated immediately after the theorem. -/
theorem sharpGrowth :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ N : ℕ, 1 ≤ N → ∀ β : ℝ, 3 / 2 ≤ β → β ≤ 2 →
        comparable c C (best β N) (growth β N)) ∧
      (∃ b : ℝ, b < 2 ∧ ∀ β : ℝ, b < β → β < 2 →
        comparable c C (allLengths β) (1 / Real.sqrt (2 - β))) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ β : ℝ, 1 ≤ β → β ≤ 3 / 2 →
        comparable c C (best β N) 1) := by
  sorry

/-- The spacetime Hilbert space in the kernel estimates. -/
abbrev SpaceTime := Lp ℂ 2 (volume : Measure (ℝ × ℝ))

/-- A bounded linear operator on the spacetime Hilbert space. -/
abbrev Operator := SpaceTime →L[ℂ] SpaceTime

/-- A complex-valued kernel on two copies of spacetime. -/
abbrev Kernel := (ℝ × ℝ) × (ℝ × ℝ) → ℂ

/-- The hypothesis of Section 2. The spatial square integral is finite for almost
every time, and its value w belongs to L² in time. -/
def kernelData (W : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (D : ℝ) (K : Kernel) : Prop :=
  0 ≤ D ∧ AEStronglyMeasurable W volume ∧ (∀ᵐ z : ℝ × ℝ ∂volume, 0 ≤ W z) ∧
  (∀ᵐ t : ℝ ∂volume, Integrable (fun x : ℝ => W (t, x) ^ 2) volume ∧
    w t = ∫ x : ℝ, W (t, x) ^ 2) ∧ MemLp w 2 volume ∧
  AEStronglyMeasurable K volume ∧
  ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂volume, ‖K p‖ ≤ D * W p.1 / Real.sqrt |p.1.1 - p.2.1| * W p.2

/-- Complex pairing integrand with the output tested by g. -/
def pairing (K : Kernel) (f g : SpaceTime) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  K p * f p.2 * conj (g p.1)

/-- A represents the absolutely convergent kernel form on the full Hilbert space. -/
def represents (K : Kernel) (A : Operator) : Prop :=
  ∀ f g : SpaceTime, Integrable (pairing K f g) volume ∧
    inner ℂ g (A f) = ∫ p, pairing K f g p

/-- Singular value number n+1 via approximation by operators of rank at most n.
Cardinal rank excludes infinite-dimensional ranges. -/
def singular (A : Operator) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ B : Operator, LinearMap.rank B.toLinearMap ≤ (n : Cardinal) ∧
    r = ‖A - B‖}

/-- The time L² norm of the squared spatial mass. -/
def massNorm (w : ℝ → ℝ) : ℝ := (eLpNorm w 2 volume).toReal

/-- Lemma 2.1. The kernel defines a compact operator with logarithmic squared
singular-value prefix bounds, uniformly in all data and lengths. -/
theorem compactKernelEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (D : ℝ) (K : Kernel),
      kernelData W w D K →
      ∃ A : Operator, represents K A ∧ IsCompactOperator A ∧ ∀ N : ℕ, 1 ≤ N →
        (∑ n ∈ Finset.range N, singular A n ^ 2) ≤
          C * D ^ 2 * massNorm w ^ 2 * Real.log (1 + (N : ℝ)) := by
  sorry

/-- Corollary 2.2. The full singular-value q-sum converges with the claimed
Schatten norm bound for every q in (2,3], for the same kernel operator. -/
theorem schattenEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (D : ℝ) (K : Kernel),
      kernelData W w D K →
      ∃ A : Operator, represents K A ∧ IsCompactOperator A ∧
        ∀ q : ℝ, 2 < q → q ≤ 3 → ∃ s : ℝ,
          HasSum (fun n : ℕ => singular A n ^ q) s ∧
          s ^ (1 / q) ≤ C * D * massNorm w / Real.sqrt (q - 2) := by
  sorry

end PalomarR367
