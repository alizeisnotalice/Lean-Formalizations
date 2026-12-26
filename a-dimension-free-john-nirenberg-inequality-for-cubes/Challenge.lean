module

public import Mathlib

/-!
# A three-level proof of the dimension-free John–Nirenberg inequality for cubes

Hexagon 2612.05986v2. The fifteen targets include the countable-family
variant in Remark 3.5. All integrals on cubes use Lebesgue measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Classical ENNReal

namespace Q19

/-- Cartesian coordinates on real d-space with product Lebesgue measure. -/
abbrev Point (d : ℕ) := Fin d → ℝ

/-- Lower corner and common side length of an axis-parallel cube. -/
abbrev Cube (d : ℕ) := Point d × ℝ

variable {d : ℕ}

/-- Closed cubes. Overlap along faces is immaterial for all the integrals. -/
def region (Q : Cube d) : Set (Point d) :=
  {x | ∀ i, Q.1 i ≤ x i ∧ x i ≤ Q.1 i + Q.2}

/-- Lebesgue volume, used on bounded sets. -/
def vol (A : Set (Point d)) : ℝ := (volume A).toReal

/-- Normalized integral on Q. -/
def avg (Q : Cube d) (f : Point d → ℝ) : ℝ :=
  (∫ x in region Q, f x) / vol (region Q)

/-- Mean oscillation around the average. -/
def oscillation (Q : Cube d) (f : Point d → ℝ) : ℝ :=
  avg Q fun x => |f x - avg Q f|

/-- B is the finite least upper bound over every positive-side subcube, including Q. -/
def Seminorm (Q : Cube d) (f : Point d → ℝ) (B : ℝ) : Prop :=
  IsLUB {v : ℝ | ∃ R : Cube d, 0 < R.2 ∧ region R ⊆ region Q ∧ v = oscillation R f} B

/-- The left hand side of (1.1) uses a strict tail. -/
def tail (Q : Cube d) (f : Point d → ℝ) (lam : ℝ) : ℝ :=
  vol {x ∈ region Q | |f x - avg Q f| > lam} / vol (region Q)

/-- The explicit dimension-independent bound in (1.1). -/
def bound (B lam : ℝ) : ℝ :=
  2 * Real.exp (-(Real.log 2 / 2 ^ 20) * (lam / B))

/-- Theorem 1.1. -/
theorem theorem_1_1 (d : ℕ) (hd : 1 ≤ d) (Q : Cube d) (hQ : 0 < Q.2)
    (f : Point d → ℝ) (hf : IntegrableOn f (region Q))
    (B : ℝ) (hB : 0 < B) (hs : Seminorm Q f B) (lam : ℝ) (hl : 0 < lam) :
    tail Q f lam ≤ bound B lam := by
  sorry

/-- The normalized ambient cube for Sections 2 and 3. -/
def rootCube (d : ℕ) : Cube d := (0, 1)

/-- Descendants in the base-r grid, at any depth including zero. -/
def Grid (r : ℕ) (Q U : Cube d) : Prop :=
  ∃ (j : ℕ) (a : Fin d → ℕ), (∀ i, a i < r ^ j) ∧
    U.2 = Q.2 / (r : ℝ) ^ j ∧ ∀ i, U.1 i = Q.1 i + (a i : ℝ) * U.2

/-- The normalization at the start of Section 2. -/
def Normalized (f : Point d → ℝ) : Prop :=
  IntegrableOn f (region (rootCube d)) ∧ avg (rootCube d) f = 0 ∧ Seminorm (rootCube d) f 1

/-- Each bit specifies the lower or upper half of one coordinate. -/
abbrev Signs (d : ℕ) := Fin d → Bool

/-- A Boolean function codes an arbitrary union of dyadic children. -/
abbrev Selection (d : ℕ) := Signs d → Bool

/-- Dyadic child with the given signs. -/
def child (U : Cube d) (v : Signs d) : Cube d :=
  (fun i => U.1 i + (if v i then U.2 / 2 else 0), U.2 / 2)

/-- The selected subset E of U. -/
def chosen (U : Cube d) (u : Selection d) : Set (Point d) :=
  {x | ∃ v : Signs d, u v = true ∧ x ∈ region (child U v)}

/-- Relative volume a. -/
def density (U : Cube d) (u : Selection d) : ℝ :=
  vol (chosen U u) / vol (region U)

/-- Margin L and the three levels from (2.2). -/
def margin : ℝ := 2 ^ 12

def levels : Finset ℕ := {19, 20, 21}

def delta (m : ℕ) : ℝ := 1 / 2 ^ m

def height (m : ℕ) : ℝ := 1 / (2 * delta m) + 3 * margin

def shift (m : ℕ) : ℝ := height m + margin

def threshold (s : ℝ) (m : ℕ) : ℝ := s - shift m

/-- B_m. -/
def levelSet (f : Point d → ℝ) (s : ℝ) (m : ℕ) : Set (Point d) :=
  {x ∈ region (rootCube d) | f x > threshold s m + margin}

/-- The particular choice of E_U in the packing estimate. -/
def largeChildren (f : Point d → ℝ) (s : ℝ) (U : Cube d) : Selection d :=
  fun v => decide (avg (child U v) f > s - margin)

/-- Proposition 2.1. Distinct parents may overlap. -/
theorem proposition_2_1 (d : ℕ) (hd : 1 ≤ d) (f : Point d → ℝ) (hf : Normalized f)
    (s : ℝ) (hs : shift 21 ≤ s) (P : Finset (Cube d))
    (hP : ∀ U ∈ P, Grid 2 (rootCube d) U ∧ avg U f ≤ threshold s 21) :
    (∑ U ∈ P, vol (chosen U (largeChildren f s U))) ≤
      (2 : ℝ) ^ (-(3 : ℝ) / 8) *
        ((3 : ℝ) / 4 * vol (levelSet f s 19) + (3 : ℝ) / 16 * vol (levelSet f s 20) +
          (1 : ℝ) / 16 * vol (levelSet f s 21)) := by
  sorry

/-- A letter is a visible sign or the hidden symbol none. -/
abbrev Letters (d : ℕ) := Fin d → Option Bool

/-- Value of a Boolean function as a real number. -/
def booleanValue (u : Selection d) (v : Signs d) : ℝ := if u v then 1 else 0

/-- Average over hidden signs, leaving the observed signs unchanged. -/
def restricted (u : Signs d → ℝ) (a : Letters d) : ℝ :=
  (∑ v : Signs d, u (fun i => (a i).getD (v i))) / (2 : ℝ) ^ d

/-- Independent observation of each sign with probability s. -/
def observe (s : ℝ) (g : Letters d → ℝ) : ℝ :=
  ∑ a : Letters d, (∏ i : Fin d, if a i = none then 1 - s else s / 2) * g a

/-- Depth-j ternary information on a parent U. The central interval is still hidden. -/
def state (U : Cube d) (x : Point d) (j : ℕ) : Letters d :=
  fun i =>
    let y := (x i - U.1 i) / U.2
    let w := 1 / (3 : ℝ) ^ j
    if y < (1 - w) / 2 then some false
    else if (1 + w) / 2 ≤ y then some true else none

/-- A new letter can only change a hidden position. -/
def reveal (a z : Letters d) : Letters d := fun i => if a i = none then z i else a i

/-- Corner of the potential in Section 3. -/
def b : ℝ := (2 : ℝ) ^ (-(11 : ℝ) / 2)

def potential (x : ℝ) : ℝ := min x b - b * x

/-- Density a_j in a state. -/
def localDensity (u : Selection d) (a : Letters d) : ℝ := restricted (booleanValue u) a

/-- The conditional loss at a given state. Each hidden letter has three equiprobable outcomes. -/
def loss (u : Selection d) (a : Letters d) : ℝ :=
  potential (localDensity u a) -
    observe (2 / 3) (fun z => potential (localDensity u (reveal a z)))

/-- H over j = 0,...,n−1. -/
def totalLoss (u : Selection d) (n : ℕ) (path : ℕ → Letters d) : ℝ :=
  ∑ j ∈ Finset.range n, loss u (path j)

/-- H^(m) keeps exactly the losses at densities at least δ_m. -/
def retained (u : Selection d) (n m : ℕ) (path : ℕ → Letters d) : ℝ :=
  ∑ j ∈ Finset.range n, if delta m ≤ localDensity u (path j) then loss u (path j) else 0

def weight (m : ℕ) : ℝ := if m = 19 then 1 / 2 else 1 / 4

/-- Choice of horizon in (3.2). -/
def LongEnough (d n : ℕ) : Prop :=
  (d : ℝ) / 3 ^ n ≤ (1 : ℝ) / 2 ^ 10 * ((1 : ℝ) / 2 ^ d)

/-- Proposition 3.1. The empty selection is allowed. -/
theorem proposition_3_1 (d : ℕ) (hd : 1 ≤ d) (U : Cube d) (hU : Grid 2 (rootCube d) U)
    (u : Selection d) (ha : density U u ≤ b) (n : ℕ) (hn : LongEnough d n) :
    (((1 : ℝ) - 1 / 2 ^ 5) / 3) * density U u ≤
      ∑ m ∈ levels, weight m * avg U (fun x => retained u n m (state U x)) := by
  sorry

/-- Constants for the test and its energy. -/
def k : ℝ := 3 / (1 - b)

def rho : ℝ := k / b

def D₀ : ℝ := k / 4

def eta : ℝ := 5 / 128

/-- G uses every loss. -/
def testValue (u : Selection d) (n : ℕ) (path : ℕ → Letters d) : ℝ :=
  1 - Real.exp (-rho * totalLoss u n path)

/-- G^(m) uses only retained losses. -/
def retainedTest (u : Selection d) (n m : ℕ) (path : ℕ → Letters d) : ℝ :=
  1 - Real.exp (-rho * retained u n m path)

/-- In the slice G_i(e,j), the first observed sign in coordinate i is e at time j. -/
def slice (U : Cube d) (u : Selection d) (n : ℕ) (i : Fin d) (e : Bool) (j : ℕ)
    (x : Point d) : ℝ :=
  testValue u n (fun l => Function.update (state U x l) i (if j ≤ l then some e else none))

/-- Equation (3.4). The slice no longer depends on x_i, so a full mean equals E_{−i}. -/
def jumps (U : Cube d) (u : Selection d) (n : ℕ) : ℝ :=
  ∑ i : Fin d, ∑ j ∈ Finset.Icc 1 n,
    (1 / (3 : ℝ) ^ j) * (1 / 2) * ∑ e : Bool,
      avg U (fun x => (slice U u n i e j x - slice U u n i e (j + 1) x) ^ 2)

/-- The one-parent energy includes the second moment of the uncentered test. -/
def energy (U : Cube d) (u : Selection d) (n : ℕ) : ℝ :=
  avg U (fun x => testValue u n (state U x) ^ 2) + eta * jumps U u n

/-- The centered test is extended by zero outside its parent. -/
def centered (U : Cube d) (u : Selection d) (n : ℕ) (x : Point d) : ℝ :=
  if x ∈ region U then testValue u n (state U x) - avg U (fun y => testValue u n (state U y))
  else 0

/-- Error e_m in (3.5). -/
def errorTerm (m : ℕ) : ℝ :=
  k ^ 2 * delta m / b * (2 + 3 * eta * Real.log (b / delta m ^ 2))

/-- Proposition 3.2. The horizon is arbitrary, and the weighted error bound is strict. -/
theorem proposition_3_2 (d : ℕ) (hd : 1 ≤ d) (U : Cube d) (hU : Grid 2 (rootCube d) U)
    (u : Selection d) (n : ℕ) :
    (∀ m ∈ levels, energy U u n ≤ 2 * avg U (fun x => retainedTest u n m (state U x)) -
      D₀ / b * avg U (fun x => retained u n m (state U x)) + errorTerm m * density U u / b) ∧
    (∑ m ∈ levels, weight m * errorTerm m) < (1 : ℝ) / 2 ^ 8 := by
  sorry

/-- Proposition 3.3. One common horizon, with arbitrary selections at distinct parents. -/
theorem proposition_3_3 (d : ℕ) (hd : 1 ≤ d) (P : Finset (Cube d))
    (hP : ∀ U ∈ P, Grid 2 (rootCube d) U) (u : Cube d → Selection d) (n : ℕ) :
    (∫ x in region (rootCube d), (∑ U ∈ P, centered U (u U) n x) ^ 2) ≤
      (7 + Real.sqrt 2) * ∑ U ∈ P, vol (region U) * energy U (u U) n := by
  sorry

/-- Lemma 3.4. Use the selection in Section 2 and the common horizon in (3.2). -/
theorem lemma_3_4 (d : ℕ) (hd : 1 ≤ d) (f : Point d → ℝ) (hf : Normalized f)
    (s : ℝ) (hs : shift 21 ≤ s) (U : Cube d) (hU : Grid 2 (rootCube d) U)
    (hu : avg U f ≤ threshold s 21) (n : ℕ) (hn : LongEnough d n)
    (m : ℕ) (hm : m ∈ levels) :
    let u := largeChildren f s U
    avg U (fun x => retainedTest u n m (state U x)) -
      3 * k / (2 * margin) * (density U u / b) ≤
        (∫ x in levelSet f s m, centered U u n x) / vol (region U) := by
  sorry

/-- Remark 3.5. A common positive bound on the two successive grids suffices. -/
theorem remark_3_5 (d : ℕ) (hd : 1 ≤ d) (Q : Cube d) (hQ : 0 < Q.2)
    (f : Point d → ℝ) (hf : IntegrableOn f (region Q))
    (B : ℝ) (hB : 0 < B)
    (hg : ∀ U R : Cube d, Grid 2 Q U → Grid 3 U R → oscillation R f ≤ B)
    (lam : ℝ) (hl : 0 < lam) : tail Q f lam ≤ bound B lam := by
  sorry

/-- Lᵖ norm of the positive part of the restricted average minus the cutoff. -/
def clippedNorm (u : Signs d → ℝ) (s σ p : ℝ) : ℝ :=
  (observe s (fun a => (max (restricted u a - σ) 0) ^ p)) ^ (1 / p)

/-- Lemma 4.1. The number of initially free signs can be zero. -/
theorem lemma_4_1 (d : ℕ) (u : Signs d → ℝ) (hu : ∀ v, 0 ≤ u v)
    (σ s t q : ℝ) (hσ : 0 ≤ σ) (hs : 1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hq : 1 < q) (hq' : q ≤ 3 / 2) :
    clippedNorm u s σ q ≤ clippedNorm u t σ (1 + s / t * (q - 1)) := by
  sorry

def epsilon : ℝ := (2 : ℝ) ^ (-(9 : ℝ) / 2)

/-- Φ from Lemma 4.2. All fractional exponents are real powers. -/
def phi (x : ℝ) : ℝ :=
  x ^ ((13 : ℝ) / 10) * (1 - epsilon + epsilon * Real.sqrt x)

/-- Mean of a Boolean function on the uniform sign cube. -/
def signMean (u : Selection d) : ℝ := (∑ v : Signs d, booleanValue u v) / (2 : ℝ) ^ d

/-- Lemma 4.2. -/
theorem lemma_4_2 (d : ℕ) (u : Selection d) :
    observe (1 / 4) (fun a => localDensity u a ^ ((13 : ℝ) / 9)) ≤ phi (signMean u) := by
  sorry

/-- Fixed lower cutoff of Section 5. -/
def sigma : ℝ := 1 / 2 ^ 17

def beta : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 5)

def tangentC (A : ℝ) : ℝ := 2 / 5 * (1 - epsilon) - 3 / 5 * epsilon * A

def tangentD (A : ℝ) : ℝ := 3 / 5 * (1 - epsilon) + 8 / 5 * epsilon * A

/-- Lemma 5.1. The multiplier c₀ applies to the sum of the two terms in (5.4). -/
theorem lemma_5_1 (A t x : ℝ) (hA : 0 < A) (hA' : A ≤ 7 / 8) (ht : 0 < t)
    (ht' : t ≤ A ^ 2 / 2 ^ 15) (hσ : sigma ≤ A ^ 2 / (3 * 2 ^ 11))
    (hx : beta * t ≤ x) (hx' : x ≤ 1) :
    phi x ≤ ((1 : ℝ) + 1 / 2 ^ 10) * (tangentC A * A ^ ((3 : ℝ) / 5) * (x - t) +
      tangentD A * A ^ (-(2 : ℝ) / 5) * (max (x - sigma) 0) ^ ((3 : ℝ) / 2)) := by
  sorry

/-- F_N at q = 3/2. The simultaneous observations at j and j+1 use the same point x. -/
def crossingMoment (U : Cube d) (u : Selection d) (N : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range N, avg U (fun x =>
    if localDensity u (state U x j) ≤ t then
      (max (localDensity u (state U x (j + 1)) - sigma) 0) ^ ((3 : ℝ) / 2)
    else 0)) / density U u

/-- A*_m in (5.7). Subtraction takes place in ℝ also for m = 19. -/
def gridBound (m : ℕ) : ℝ := (2 : ℝ) ^ (-2 - (3 + 17 * ((m : ℝ) - 20)) / 128)

/-- Lemma 5.2 under the Section 5 normalization 0 < a ≤ b. -/
theorem lemma_5_2 (d : ℕ) (hd : 1 ≤ d) (U : Cube d) (hU : Grid 2 (rootCube d) U)
    (u : Selection d) (ha : 0 < density U u) (ha' : density U u ≤ b)
    (N : ℕ) (hN : 1 ≤ N) (m : ℕ) (hm : m ∈ levels) :
    crossingMoment U u N (delta m) ≤ gridBound m := by
  sorry

/-- Lemma 6.1. Both inequalities hold including zeros, with 0 log 0 = 0. -/
theorem lemma_6_1 (x y c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (ht : x + y + c = 3) (hs : 2 ≤ x + y) (v : ℝ) (hv : 0 < v) :
    (x - 1) ^ 2 + (y - 1) ^ 2 ≤ 2 * (x * Real.log x + y * Real.log y + c * Real.log c) ∧
    (Real.exp (-v * x) - Real.exp (-v)) ^ 2 + (Real.exp (-v * y) - Real.exp (-v)) ^ 2 ≤
      1 / 2 * (1 - Real.exp (-v)) ^ 2 * (1 + Real.exp (-2 * v)) *
        ((x - 1) ^ 2 + (y - 1) ^ 2) := by
  sorry

/-- L from (6.2), with the prescribed value at zero. -/
def jumpBound (z : ℝ) : ℝ :=
  let v := rho * z
  if z = 0 then 0 else 3 / 2 * (1 - Real.exp (-v)) ^ 2 *
    (1 + Real.exp (-2 * v)) * Real.log (b / z ^ 2)

/-- Lemma 6.2. -/
theorem lemma_6_2 (z : ℝ) (hz : 0 ≤ z) (hb : z ≤ b * (1 - b)) :
    let v := rho * z
    eta * jumpBound z + D₀ * ((1 - b) * (1 - Real.exp (-2 * v)) +
      z / b * Real.exp (-2 * v)) ≤ 1 - Real.exp (-2 * v) := by
  sorry

section ProductVariance

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Average of the variance in coordinate i. The overwritten x_i is integrated out. -/
def coordinateVariance (μ : ∀ i, Measure (X i)) (F : (∀ i, X i) → ℝ) (i : ι) : ℝ≥0∞ :=
  ∫⁻ x, ProbabilityTheory.evariance (fun y => F (Function.update x i y)) (μ i)
    ∂(Measure.infinitePi μ)

/-- V_ξ, with nonnegative extended sums to allow arbitrary product index sets. -/
def weightedVariance (μ : ∀ i, Measure (X i)) (F : (∀ i, X i) → ℝ) (ξ : ι → ℝ) : ℝ≥0∞ :=
  ProbabilityTheory.evariance F (Measure.infinitePi μ) +
    ∑' i, ENNReal.ofReal (ξ i - 1) * coordinateVariance μ F i

/-- Lemma 7.1. The family of functions is finite and all functions use the same product. -/
theorem lemma_7_1 (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (N : ℕ) (F : Fin N → (∀ i, X i) → ℝ) (hF : ∀ j, MemLp (F j) 2 (Measure.infinitePi μ))
    (ξ : Fin N → ι → ℝ) (hξ : ∀ j i, 1 ≤ ξ j i) (K : ℝ)
    (hK : ∀ i, (∑ j : Fin N, (ξ j i)⁻¹) ≤ K) :
    ProbabilityTheory.evariance (fun x => ∑ j : Fin N, F j x) (Measure.infinitePi μ) ≤
      ENNReal.ofReal K * ∑ j : Fin N, weightedVariance μ (F j) (ξ j) := by
  sorry

end ProductVariance

/-- The near interval is open at both endpoints. -/
def Near (c : ℝ) : Prop := -8 < c ∧ c < 9

/-- Current weights obey the reset rule from Section 7. -/
def CurrentWeight (c ξ : ℝ) : Prop := 1 ≤ ξ ∧ (Near c → ξ = 1)

/-- Next weight as a function of the new center and the old weight. -/
def nextWeight (c' ξ : ℝ) : ℝ := if Near c' then 1 else Real.sqrt 2 * ξ

def cutVariance (p : ℝ) : ℝ := p * (1 - p)

/-- B(c,ξ,p) vanishes at both endpoints and beyond. -/
def coefficient (c ξ p : ℝ) : ℝ :=
  if p ∈ Set.Ioo 0 1 then
    if Near c then eta * |p - c|
    else (ξ * (2 * Real.sqrt 2 - 2) - 1) * cutVariance p + ξ * (2 - Real.sqrt 2) / 3
  else 0

/-- Lemma 7.2. Both child coefficients use their updated centers and weights.
The final clause also records the behavior of a cut outside the open interval. -/
theorem lemma_7_2 (c ξ : ℝ) (hξ : CurrentWeight c ξ) (p : ℝ) :
    (p ∈ Set.Ioo 0 1 →
      (ξ - 1) * cutVariance p ≤ coefficient c ξ p ∧
      (ξ - 1) * (min p (1 - p)) ^ 2 +
        (coefficient (2 * c) (nextWeight (2 * c) ξ) (2 * p) +
         coefficient (2 * c - 1) (nextWeight (2 * c - 1) ξ) (2 * p - 1)) / 2 ≤
        coefficient c ξ p) ∧
    (p ∉ Set.Ioo 0 1 → 2 * p ∉ Set.Ioo 0 1 ∧ 2 * p - 1 ∉ Set.Ioo 0 1) := by
  sorry

end Q19
