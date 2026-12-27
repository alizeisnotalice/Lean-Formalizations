module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Classical

namespace PalomarQ21

abbrev Point (n : ℕ) := Fin n → ℝ

/-- Closed centered cube of side b. -/
def cube {n : ℕ} (x : Point n) (b : ℝ) : Set (Point n) :=
  {y | ∀ i, |y i - x i| ≤ b / 2}

def average {n : ℕ} (μ : Measure (Point n)) (x : Point n) (b : ℝ) : ℝ≥0∞ :=
  μ (cube x b) / (ENNReal.ofReal b) ^ n

def maximal {n : ℕ} (f : Point n → ℝ) (x : Point n) : ℝ≥0∞ :=
  ⨆ b : ℝ, ⨆ (_ : 0 < b),
    average ((volume : Measure (Point n)).withDensity (fun y => ENNReal.ofReal |f y|)) x b

/-- Optimal weak (1,1) constant, with a strict superlevel set. -/
def weakConstant (n : ℕ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ f : Point n → ℝ, Integrable f volume →
    ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * volume {x | ENNReal.ofReal t < maximal f x} ≤
        C * (∫⁻ y, ENNReal.ofReal |f y| ∂volume)}

def ell : ℝ := Real.log 2

def L (q : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (2 * Real.pi))) *
    ∫ p in (0 : ℝ)..q, (1 - ell * p) / Real.sqrt (p * (1 - p))

def a (m : ℕ) : ℝ := 1 - 1 / (m : ℝ)

def P (m : ℕ) : ℝ := 2 * a m - 1 / ell

def scaleIndex (n m : ℕ) : ℕ := ⌊(n : ℝ) * P m⌋₊

def frac (n j : ℕ) : ℝ := (j : ℝ) / n

def side (n j : ℕ) : ℝ := (2 : ℝ) ^ frac n j

def level (n m : ℕ) : ℝ≥0∞ := ((m : ℝ≥0∞) ^ n)⁻¹

def site {n m : ℕ} (d : Point n) (k : Fin n → Fin m) : Point n :=
  fun i => ((k i).val : ℝ) * d i

def grid {n : ℕ} (m : ℕ) (d : Point n) : Measure (Point n) :=
  level n m • (∑ k : Fin n → Fin m, Measure.dirac (site d k))

/-- One spacing vector d for all j. The finite maximum may equal the level. -/
def gridConstant (n m : ℕ) : ℝ≥0∞ :=
  ⨆ d : Point n, ⨆ (_ : ∀ i, d i ∈ Set.Icc (1 : ℝ) ((2 : ℝ) ^ P m)),
    level n m * volume {x | ∃ j : ℕ, j ≤ scaleIndex n m ∧
      level n m ≤ average (grid m d) x (side n j)}

/-- Theorem 1.1. -/
theorem centered_cube_lower_bound :
    ENNReal.ofReal (L (2 - 1 / ell)) ≤
      liminf (fun n : ℕ => weakConstant n / ENNReal.ofReal (Real.sqrt n)) atTop ∧
    28838 / 100000 < L (2 - 1 / ell) := by
  sorry

/-- Theorem 1.2. -/
theorem finite_grid_lower_bound (m : ℕ) (hm : 4 ≤ m) :
    ENNReal.ofReal (L (P m)) ≤
      liminf (fun n : ℕ => gridConstant n m / ENNReal.ofReal (Real.sqrt n)) atTop ∧
    9515 / 100000 < L (P 4) := by
  sorry

/-- One trial per coordinate consists of (S, index of grid site, unit-side noise). -/
abbrev Trial (n m : ℕ) := Fin n → ℝ × Fin m × ℝ

def logSpacingLaw (m : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * a m * ell)) • Measure.dirac (0 : ℝ) +
  ENNReal.ofReal (1 / (2 * a m)) • (volume.restrict (Set.Ioo (0 : ℝ) (P m)))

def indexLaw (m : ℕ) : Measure (Fin m) :=
  (m : ℝ≥0∞)⁻¹ • (∑ k : Fin m, Measure.dirac k)

def unitNoise : Measure ℝ := volume.restrict (Set.Icc (-(1 : ℝ) / 2) (1 / 2))

def law (n m : ℕ) : Measure (Trial n m) :=
  Measure.pi (fun _ : Fin n => (logSpacingLaw m).prod ((indexLaw m).prod unitNoise))

def spacing {n m : ℕ} (ω : Trial n m) (i : Fin n) : ℝ := (2 : ℝ) ^ (ω i).1

/-- The sampling side is always b_j, even for tests at larger sides. -/
def center {n m : ℕ} (j : ℕ) (ω : Trial n m) (i : Fin n) : ℝ :=
  ((ω i).2.1.val : ℝ) * spacing ω i + side n j * (ω i).2.2

def hits {n m : ℕ} (j : ℕ) (b : ℝ) (ω : Trial n m) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun k : Fin m =>
    |(k.val : ℝ) * spacing ω i - center j ω i| ≤ b / 2)).card

def doubles {n m : ℕ} (j : ℕ) (ω : Trial n m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => hits j (side n j) ω i = 2)

def conditionEvent {n : ℕ} (m j : ℕ) (D : Finset (Fin n)) : Set (Trial n m) :=
  {ω | doubles j ω = D}

def conditionalLaw {n : ℕ} (m j : ℕ) (D : Finset (Fin n)) : Measure (Trial n m) :=
  let E := conditionEvent m j D
  ((law n m) E)⁻¹ • (law n m).restrict E

/-- Number of coordinates single at b_j and double by b_(j+h). -/
def arrivals {n m : ℕ} (j h : ℕ) (ω : Trial n m) : ℕ :=
  (Finset.univ.filter (fun i =>
    hits j (side n j) ω i = 1 ∧ hits j (side n (j + h)) ω i = 2)).card

def z (u : ℝ) : ℝ := (1 + (2 : ℝ) ^ u) / 2

def F (p u : ℝ) : ℝ := z u * (Real.log (z u) / ell) + p * (z u - 1)

def rate (p : ℝ) : ℝ := (1 + ell * p) / 2

def rho (m : ℕ) : ℝ := a m * ((2 : ℝ) ^ P m - 1) / P m

def binomialMass (r k : ℕ) (q : ℝ) : ℝ :=
  if k ≤ r then (Nat.choose r k : ℝ) * q ^ k * (1 - q) ^ (r - k) else 0

/-- Lemma 3.1. The same quadratic remainder bound works throughout the interval. -/
theorem transition_probability (m : ℕ) (hm : 4 ≤ m)
    (l r : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r < P m) :
    rho m < 1 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n j : ℕ, 0 < n → j ≤ scaleIndex n m →
      frac n j ∈ Set.Icc l r →
      (∀ u : ℝ, u ∈ Set.Icc 0 (P m - frac n j) →
        (∀ i : Fin n, ((law n m) {ω | hits j (side n j) ω i = 1 ∧
          hits j (side n j * (2 : ℝ) ^ u) ω i = 2}).toReal = F (frac n j) u) ∧
        |F (frac n j) u - rate (frac n j) * u| ≤ C * u ^ 2 ∧
        F (frac n j) u ≤ a m * ((2 : ℝ) ^ u - 1) ∧
        a m * ((2 : ℝ) ^ u - 1) ≤ rho m * u) ∧
      (∀ D : Finset (Fin n), D.card = j →
        0 < (law n m) (conditionEvent m j D) ∧
        (law n m) (conditionEvent m j D) < ⊤ ∧
        ∀ h : ℕ, h ≤ scaleIndex n m - j →
          (∀ k : ℕ, ((conditionalLaw m j D) {ω | arrivals j h ω = k}).toReal =
            binomialMass (n - j) k (F (frac n j) (frac n h) / (1 - frac n j))) ∧
          (∫ ω, (arrivals j h ω : ℝ) ∂(conditionalLaw m j D)) =
            (n : ℝ) * F (frac n j) (frac n h)) := by
  sorry

def horizon (n : ℕ) : ℕ := ⌊Real.sqrt n⌋₊

def gamma (C : ℝ) (n j : ℕ) : ℝ :=
  rate (frac n j) + C * (horizon n : ℝ) / n

/-- Lemma 3.2. Both the constant and the threshold in n are uniform in j and D. -/
theorem short_range_ballot (m : ℕ) (hm : 4 ≤ m)
    (l r : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r < P m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ scaleIndex n m →
      frac n j ∈ Set.Icc l r → ∀ D : Finset (Fin n), D.card = j →
      gamma C n j < 1 ∧
      1 - gamma C n j ≤ ((conditionalLaw m j D)
        {ω | ∀ h : ℕ, 1 ≤ h → h ≤ horizon n → arrivals j h ω < h}).toReal := by
  sorry

/-- Lemma 3.3. Uniform little-o, with a strict lower cutoff and inclusive upper cutoff. -/
theorem long_range_tail (m : ℕ) (hm : 4 ≤ m)
    (l r : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hr : r < P m) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ scaleIndex n m →
      frac n j ∈ Set.Icc l r → ∀ D : Finset (Fin n), D.card = j →
      ((conditionalLaw m j D) {ω | ∃ h : ℕ, horizon n < h ∧ h ≤ scaleIndex n m - j ∧
        h ≤ arrivals j h ω}).toReal < ε := by
  sorry

end PalomarQ21

end
