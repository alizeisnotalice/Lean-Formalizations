module

public import Mathlib

/-! # Sharp Growth and the Orlicz Endpoint in Lépingle's Inequality

Independent comparison statements for Hexagon 2612.07283v3. Both variation
functionals use the entire list of successive increments of each partition. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PalomarR256

/-- A rule assigning a size to a finite list of increment lengths. -/
abbrev Rule := (m : ℕ) → (Fin m → ℝ) → ℝ≥0∞

/-- The homogeneous r-size of the successive increments. -/
def powerSize (r : ℝ) : Rule :=
  fun _ a => ENNReal.ofReal ((∑ j, (a j) ^ r) ^ (1 / r))

/-- The iterated logarithm L, with the harmless Lean value at zero. -/
def iterLog (u : ℝ) : ℝ :=
  Real.log (Real.log (Real.exp (Real.exp 1) + 1 / u))

/-- The exact gauge Ψα from Theorem 1.2, including the critical α = 1. -/
def gauge (α u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, 2 * t * (iterLog t) ^ (-α)

/-- The Luxemburg size on one partition. Its infimum may be zero. -/
def orliczSize (α : ℝ) : Rule :=
  fun _ a => ⨅ b : ℝ, ⨅ (_ : 0 < b), ⨅ (_ : (∑ j, gauge α (a j / b)) ≤ 1),
    ENNReal.ofReal b

/-- Supremum over all finite strictly increasing partitions, with multiplicities. -/
def variation {I H Ω : Type*} [LinearOrder I] [NormedAddCommGroup H]
    (R : Rule) (M : I → Ω → H) (ω : Ω) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨆ t : Fin (m + 1) → I, ⨆ (_ : StrictMono t),
    R m (fun j => ‖M (t j.succ) ω - M (t j.castSucc) ω‖)

/-- The growth factor Aᵣ. -/
def growth (r : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 + 1 / (r - 2)))

/-- Exponent of the martingale weight characteristic. -/
def weightPower (p : ℝ) : ℝ := max 1 (1 / (p - 1))

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [LinearOrder I]

/-- The martingale Aₚ characteristic using nonnegative conditional expectations. -/
def characteristic (p : ℝ) (P : Measure Ω) (ℱ : Filtration I mΩ)
    (w : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ i, essSup (fun ω => condLExp (ℱ i) P w ω *
    (condLExp (ℱ i) P (fun x => (w x) ^ (-1 / (p - 1))) ω) ^ (p - 1)) P

/-- Weighted Lᵖ norm of a nonnegative extended function. -/
def strongNorm (p : ℝ) (P : Measure Ω) (w g : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, (g ω) ^ p * w ω ∂P) ^ (1 / p)

/-- Unweighted weak (1,1) quasi-norm. -/
def weakNorm (P : Measure Ω) (g : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ (_ : 0 < t), ENNReal.ofReal t * P {ω | ENNReal.ofReal t < g ω}

/-- All weighted strong inequalities with a common coefficient, over all discrete horizons.
Complex Hilbert spaces are included by restriction of scalars to the reals. -/
def strongBound (R : Rule) (p C : ℝ) : Prop :=
  ∀ (S : Type) [m : MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (f : S → H), Integrable f P →
    ∀ w : S → ℝ≥0∞, AEMeasurable w P → (∀ᵐ x ∂P, 0 < w x ∧ w x < ⊤) →
      characteristic p P ℱ w < ⊤ →
      strongNorm p P w (variation R (fun i => condExp (ℱ i) P f)) ≤
        ENNReal.ofReal C * (characteristic p P ℱ w) ^ (weightPower p) *
          strongNorm p P w (fun x => ENNReal.ofReal ‖f x‖)

/-- The absolute weak estimate over the same Hilbert spaces and probability spaces. -/
def weakBound (R : Rule) (C : ℝ) : Prop :=
  ∀ (S : Type) [m : MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (f : S → H), Integrable f P →
      weakNorm P (variation R (fun i => condExp (ℱ i) P f)) ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂P

/-- Unweighted comparison norm on the output. None means weak L¹, some p means strong Lᵖ. -/
def outputNorm (mode : Option ℝ) (P : Measure Ω) (g : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  match mode with
  | none => weakNorm P g
  | some p => strongNorm p P (fun _ => 1) g

/-- A finite real Gaussian martingale whose output strictly exceeds a proposed estimate.
The input is its terminal value. All adjacent increments are independent. -/
def gaussianExample (R : Rule) (mode : Option ℝ) (C : ℝ) : Prop :=
  ∃ (S : Type) (m : MeasurableSpace S),
    letI : MeasurableSpace S := m
    ∃ (P : Measure S) (N : ℕ) (ℱ : Filtration (Fin (N + 1)) m)
      (M : Fin (N + 1) → S → ℝ),
      IsProbabilityMeasure P ∧ Martingale M ℱ P ∧ IsGaussianProcess M P ∧
      iIndepFun (fun j : Fin N => fun x => M j.succ x - M j.castSucc x) P ∧
      ENNReal.ofReal C * strongNorm (mode.getD 1) P (fun _ => 1)
        (fun x => ENNReal.ofReal ‖M (Fin.last N) x‖) < outputNorm mode P (variation R M)

/-- A matching Gaussian lower bound for all r in a right neighborhood of 2. -/
def lowerGrowth (mode : Option ℝ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 2 < r → r < 2 + δ →
    gaussianExample (powerSize r) mode (c * growth r)

/-- Theorem 1.1. Weighted strong and unweighted weak variation bounds with sharp growth. -/
theorem theorem_1_1 :
    (∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
      ∀ r : ℝ, 2 < r → strongBound (powerSize r) p (C * growth r)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 < r → weakBound (powerSize r) (C * growth r)) ∧
    (∀ p : ℝ, 1 < p → lowerGrowth (some p)) ∧ lowerGrowth none := by sorry

/-- Theorem 1.2. The critical Orlicz estimates and failure at every lower exponent. -/
theorem theorem_1_2 :
    (∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧ strongBound (orliczSize 1) p C) ∧
    (∃ C : ℝ, 0 < C ∧ weakBound (orliczSize 1) C) ∧
    (∀ α : ℝ, 0 ≤ α → α < 1 →
      (∀ p : ℝ, 1 < p → ∀ C : ℝ, 0 < C → gaussianExample (orliczSize α) (some p) C) ∧
      (∀ C : ℝ, 0 < C → gaussianExample (orliczSize α) none C)) := by sorry

end PalomarR256
