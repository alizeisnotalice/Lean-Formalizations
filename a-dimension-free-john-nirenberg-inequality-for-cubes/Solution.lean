module

public import Mathlib
public import Solution.ProductVariance
public import PaperV2.GridRemark
public import PaperV2.NumberedScalar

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

/-- Lᵖ norm of the positive part of the restricted average minus the cutoff. -/
def clippedNorm (u : Signs d → ℝ) (s σ p : ℝ) : ℝ :=
  (observe s (fun a => (max (restricted u a - σ) 0) ^ p)) ^ (1 / p)

def epsilon : ℝ := (2 : ℝ) ^ (-(9 : ℝ) / 2)

/-- Φ from Lemma 4.2. All fractional exponents are real powers. -/
def phi (x : ℝ) : ℝ :=
  x ^ ((13 : ℝ) / 10) * (1 - epsilon + epsilon * Real.sqrt x)

/-- Mean of a Boolean function on the uniform sign cube. -/
def signMean (u : Selection d) : ℝ := (∑ v : Signs d, booleanValue u v) / (2 : ℝ) ^ d

/-- Fixed lower cutoff of Section 5. -/
def sigma : ℝ := 1 / 2 ^ 17

def beta : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 5)

def tangentC (A : ℝ) : ℝ := 2 / 5 * (1 - epsilon) - 3 / 5 * epsilon * A

def tangentD (A : ℝ) : ℝ := 3 / 5 * (1 - epsilon) + 8 / 5 * epsilon * A

/-- F_N at q = 3/2. The simultaneous observations at j and j+1 use the same point x. -/
def crossingMoment (U : Cube d) (u : Selection d) (N : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range N, avg U (fun x =>
    if localDensity u (state U x j) ≤ t then
      (max (localDensity u (state U x (j + 1)) - sigma) 0) ^ ((3 : ℝ) / 2)
    else 0)) / density U u

/-- A*_m in (5.7). Subtraction takes place in ℝ also for m = 19. -/
def gridBound (m : ℕ) : ℝ := (2 : ℝ) ^ (-2 - (3 + 17 * ((m : ℝ) - 20)) / 128)

/-- L from (6.2), with the prescribed value at zero. -/
def jumpBound (z : ℝ) : ℝ :=
  let v := rho * z
  if z = 0 then 0 else 3 / 2 * (1 - Real.exp (-v)) ^ 2 *
    (1 + Real.exp (-2 * v)) * Real.log (b / z ^ 2)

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



open JohnNirenberg
set_option maxHeartbeats 1500000

/-- Pass from a closed sup ball to its lower corner and side length. -/
def box (V : JohnNirenberg.Cube d) : Cube d :=
  (fun i => V.center i - V.radius, 2 * V.radius)

/-- Every input cube of positive side has a ball representative. -/
lemma represents (U : Cube d) (hu : 0 < U.2) :
    ∃ V : JohnNirenberg.Cube d, box V = U := by
  refine ⟨⟨fun i => U.1 i + U.2 / 2, U.2 / 2, half_pos hu⟩, ?_⟩
  apply Prod.ext
  · funext i
    dsimp [box]
    ring
  · dsimp [box]
    ring

/-- The carrier includes the same faces in both descriptions. -/
lemma region_box (V : JohnNirenberg.Cube d) : region (box V) = V.carrier := by
  rw [V.box]
  ext x
  simp only [region, box, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const,
    Set.mem_Icc, show ∀ i, V.center i - V.radius + 2 * V.radius = V.center i + V.radius
      from fun i => by ring]

/-- The two mean conventions agree without a measurability requirement. -/
lemma avg_box (V : JohnNirenberg.Cube d) (f : Point d → ℝ) :
    avg (box V) f = mean V f := by
  rw [avg, region_box, mean_eq] <;> rfl

/-- Translation of the ordinary mean oscillation. -/
lemma osc_box (V : JohnNirenberg.Cube d) (f : Point d → ℝ) :
    oscillation (box V) f = JohnNirenberg.oscillation V f := by
  simp only [oscillation, JohnNirenberg.oscillation, avg_box]

/-- Each new digit appends to the existing base-r address. -/
lemma grid_step {r : ℕ} [NeZero r] {Q : Cube d} {V : JohnNirenberg.Cube d}
    (h : Grid r Q (box V)) (i : Digit d r) : Grid r Q (box (V.child i)) := by
  obtain ⟨j, a, ha, hs, hx⟩ := h
  refine ⟨j+1, fun l => a l * r + (i l).val, fun l => ?_, ?_, fun l => ?_⟩
  · rw [pow_succ]
    have hh := Nat.mul_le_mul_right r (show a l + 1 ≤ r ^ j from ha l)
    simp only [Nat.add_mul, one_mul] at hh
    have hi := (i l).isLt
    change a l * r + (i l).val < r ^ j * r
    omega
  · change 2 * V.radius = _ at hs
    change 2 * (V.radius / r) = _
    rw [pow_succ, ← div_div, ← hs]
    ring
  · specialize hx l
    simp only [box, JohnNirenberg.Cube.child] at hx ⊢
    push_cast
    have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    rw [show V.center l = Q.1 l + (a l : ℝ) * (2 * V.radius) + V.radius by linarith]
    field_simp
    ring

/-- The address of the original cube has no digits. -/
lemma grid_self (r : ℕ) (Q : Cube d) : Grid r Q Q :=
  ⟨0, fun _ => 0, by simp, by simp, by simp⟩

/-- Translate a bound on the two grids directly to the exponential estimate. -/
lemma grid_tail (hd : 1 ≤ d) (V : JohnNirenberg.Cube d) (f : Point d → ℝ)
    (hf : IntegrableOn f (region (box V))) (B : ℝ) (hB : 0 < B)
    (h : ∀ U, PaperV2.GridTest V U → JohnNirenberg.oscillation U f ≤ B)
    (lam : ℝ) (hl : 0 < lam) : tail (box V) f lam ≤ bound B lam := by
  rw [region_box] at hf
  rw [tail, avg_box, region_box, bound, ← mul_div_assoc]
  exact PaperV2.grid_remark hd hf B hB h lam hl

/-- Theorem 1.1. -/
theorem theorem_1_1 (d : ℕ) (hd : 1 ≤ d) (Q : Cube d) (hQ : 0 < Q.2)
    (f : Point d → ℝ) (hf : IntegrableOn f (region Q))
    (B : ℝ) (hB : 0 < B) (hs : Seminorm Q f B) (lam : ℝ) (hl : 0 < lam) :
    tail Q f lam ≤ bound B lam := by
  obtain ⟨V, rfl⟩ := represents Q hQ
  refine grid_tail hd V f hf B hB ?_ lam hl
  rintro U ⟨W, hw, hu⟩
  apply hs.1
  refine ⟨box U, mul_pos zero_lt_two U.pos, ?_, (osc_box U f).symm⟩
  rw [region_box, region_box]
  exact hu.subset.trans hw.subset

/-- Remark 3.5. A common positive bound on the two successive grids suffices. -/
theorem remark_3_5 (d : ℕ) (hd : 1 ≤ d) (Q : Cube d) (hQ : 0 < Q.2)
    (f : Point d → ℝ) (hf : IntegrableOn f (region Q))
    (B : ℝ) (hB : 0 < B)
    (hg : ∀ U R : Cube d, Grid 2 Q U → Grid 3 U R → oscillation R f ≤ B)
    (lam : ℝ) (hl : 0 < lam) : tail Q f lam ≤ bound B lam := by
  obtain ⟨V, rfl⟩ := represents Q hQ
  have dy {U : JohnNirenberg.Cube d} (h : PaperV2.Desc V U) :
      Grid 2 (box V) (box U) := by
    induction h with
    | root => exact grid_self _ _
    | child _ i ih => exact grid_step ih i
  have tri {U R : JohnNirenberg.Cube d} (h : PaperV2.TriDesc U R) :
      Grid 3 (box U) (box R) := by
    induction h with
    | root => exact grid_self _ _
    | child _ i ih => exact grid_step ih i
  refine grid_tail hd V f hf B hB ?_ lam hl
  rintro R ⟨U, hu, hr⟩
  rw [← osc_box]
  exact hg _ _ (dy hu) (tri hr)

/-- The normalized unit cube as a closed ball. -/
def unitBox (d : ℕ) : JohnNirenberg.Cube d := ⟨fun _ => 1/2, 1/2, by norm_num⟩

/-- The two unit cube conventions agree. -/
lemma unit_eq (d : ℕ) : rootCube d = box (unitBox d) := by
  apply Prod.ext
  · funext i
    norm_num [rootCube, box, unitBox]
  · norm_num [rootCube, box, unitBox]

/-- Decode a dyadic address by removing its least significant digits. -/
lemma decode {V : JohnNirenberg.Cube d} {U : Cube d} (h : Grid 2 (box V) U) :
    ∃ W, PaperV2.Desc V W ∧ box W = U := by
  obtain ⟨j,a,ha,hs,hx⟩ := h
  induction j generalizing U a with
  | zero =>
    refine ⟨V, .root, Prod.ext ?_ ?_⟩
    · funext i
      have h0 : a i = 0 := by have := ha i; rw [pow_zero] at this; omega
      simpa [h0] using (hx i).symm
    · simpa using hs.symm
  | succ j ih =>
    let U' : Cube d := (fun i => (box V).1 i + ((a i / 2 : ℕ) : ℝ) * (2 * U.2), 2 * U.2)
    have hs' : U'.2 = (box V).2 / (↑(2:ℕ) : ℝ) ^ j := by
      dsimp [U']
      rw [hs, pow_succ]
      push_cast
      ring
    obtain ⟨W, hw, he⟩ := ih (U := U') (a := fun i => a i / 2)
      (fun i => (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by rw [← pow_succ]; exact ha i))
      hs' (fun _ => rfl)
    let v : Digit d 2 := fun i => ⟨a i % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨W.child v, .child hw v, Prod.ext ?_ ?_⟩
    · funext i
      have h₁ := congrArg (fun B : Cube d => B.1 i) he
      have h₂ := congrArg Prod.snd he
      have h₃ : (a i : ℝ) = ((a i % 2 : ℕ) : ℝ) + 2 * ((a i / 2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div (a i) 2).symm
      simp only [box, U'] at h₁ h₂
      rw [hx i, h₃]
      simp only [box, JohnNirenberg.Cube.child, v, Nat.cast_ofNat]
      rw [show W.radius = U.2 by linarith]
      linarith
    · have h₂ := congrArg Prod.snd he
      norm_num [box, U', JohnNirenberg.Cube.child] at h₂ ⊢
      linarith

/-- Dyadic families can be indexed by genuine positive-side balls with no multiplicity. -/
lemma family (P : Finset (Cube d)) (hP : ∀ U ∈ P, Grid 2 (rootCube d) U) :
    ∃ F : Finset (JohnNirenberg.Cube d), (∀ W ∈ F, PaperV2.Desc (unitBox d) W) ∧
      (∀ W ∈ F, box W ∈ P) ∧
      ∀ g : Cube d → ℝ, (∑ U ∈ P, g U) = ∑ W ∈ F, g (box W) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert U P hU ih =>
    have h := hP U (Finset.mem_insert_self _ _)
    rw [unit_eq] at h
    obtain ⟨W, hw, rfl⟩ := decode h
    obtain ⟨F,hF,hmem,he⟩ := ih fun V hV => hP V (Finset.mem_insert_of_mem hV)
    have hn : W ∉ F := fun h => hU (hmem W h)
    refine ⟨insert W F, ?_, ?_, fun g => ?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro hw hF
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hmem _ hA)
    · rw [Finset.sum_insert hU, Finset.sum_insert hn, he]

/-- Only the upper-bound half of the normalized seminorm is needed here. -/
lemma normalized_box {f : Point d → ℝ} (hf : Normalized f) :
    JohnNirenberg.Normalized (unitBox d) f := by
  unfold Normalized at hf
  rw [unit_eq, region_box, avg_box] at hf
  refine ⟨hf.1, hf.2.1, fun U hU => hf.2.2.1 ?_⟩
  exact ⟨box U, mul_pos zero_lt_two U.pos, by rw [region_box, region_box]; exact hU, (osc_box U f).symm⟩

/-- Boolean selections are genuine Boolean inputs to the mask estimates. -/
lemma boolean_input (u : Selection d) : Masks.Boolean (booleanValue u) := by
  intro v
  unfold booleanValue
  split <;> simp

/-- The fair product law is the normalized counting measure. -/
lemma fair_avg_eq (u : Signs d → ℝ) :
    (∑ v, u v) / (2:ℝ)^d = (Masks.fair.tensor d).avg u := by
  simp only [Law.avg, Law.tensor, Masks.fair, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, div_pow, one_pow, ← Finset.mul_sum]
  ring

/-- Filling the hidden signs gives the project operator. -/
lemma restricted_eq (u : Signs d → ℝ) (a : Letters d) :
    restricted u a = Masks.project u a := fair_avg_eq (fun v => u (Masks.fill a v))

/-- The independent erasure law in the finite-sum notation. -/
lemma observe_eq (s : Set.Icc (0:ℝ) 1) (g : Letters d → ℝ) :
    observe s.val g = ((Masks.letter s).tensor d).avg g := by
  unfold observe Law.avg
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases h : a i <;> simp [Masks.letter, h]

/-- The two expressions for the corner differ only in the placement of the minus sign. -/
lemma b_eq : b = Three.b := by rw [b, Three.b, neg_div]

/-- The exact coefficient in the exponential test. -/
lemma rho_eq : rho = Three.ρ := by rw [rho, k, b_eq] <;> rfl

/-- The loss is independent of how a hidden coordinate is represented. -/
lemma loss_eq (u : Selection d) : loss u = Three.gap (booleanValue u) := by
  have hp (x : ℝ) : potential x = Three.φ x := by
    rw [potential, b_eq]
    rcases le_total x Three.b with h | h
    · rw [min_eq_left h, Three.φ_small h]; ring
    · rw [min_eq_right h, Three.φ_large h]; ring
  have hr (a z : Letters d) : reveal a z = Masks.merge a z := by
    funext i
    unfold reveal Masks.merge
    cases a i <;> rfl
  funext a
  unfold loss
  change _ - observe Masks.reveal.val _ = _
  rw [observe_eq Masks.reveal]
  simp only [hp, localDensity, restricted_eq, hr, Three.gap, Three.potential, Masks.observe]

/-- Each geometric half has the matching lower corner. -/
lemma child_eq (V : JohnNirenberg.Cube d) (v : Signs d) :
    child (box V) v = box (Three.half V v) := by
  apply Prod.ext
  · funext i
    cases h : v i <;> norm_num [child, box, Three.half, Three.halves,
      JohnNirenberg.Cube.child, h, Three.bitIndex] <;> ring
  · norm_num [child, box, Three.half, JohnNirenberg.Cube.child] <;> ring

/-- On the interior of a half, exactly one of the closed halves can contribute. -/
lemma density_eq (V : JohnNirenberg.Cube d) (u : Selection d) :
    density (box V) u = Masks.density (booleanValue u) := by
  let E := chosen (box V) u
  have he (x : Point d) : x ∈ E ↔
      ∃ v : Signs d, u v = true ∧ x ∈ (Three.half V v).carrier := by
    simp only [E, chosen, Set.mem_setOf_eq, child_eq, region_box]
  have hm : MeasurableSet E := by
    have h : E = ⋃ v : Signs d, ⋃ (_ : u v = true), (Three.half V v).carrier := by
      ext x
      simp only [he, Set.mem_iUnion, exists_prop]
    rw [h]
    exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => (Three.half V v).measurable
  have hsub : E ⊆ V.carrier := by
    intro x hx
    obtain ⟨v, _, hv⟩ := (he x).mp hx
    exact Three.half_subset V v hv
  have ha : density (box V) u = mean V (E.indicator (fun _ => (1:ℝ))) := by
    rw [density, region_box, mean_eq, setIntegral_indicator hm,
      Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one] <;> rfl
  rw [ha, Three.mean_half ((integrableOn_const (C := (1:ℝ)) V.finite).indicator hm)]
  apply Law.avg_congr
  intro v
  refine Eq.trans (mean_congr (g := fun _ => booleanValue u v) ?_) (mean_const _ _)
  intro x hx
  have hx' : x ∈ E ↔ u v = true := by
    constructor
    · intro h
      obtain ⟨w,hw,hxw⟩ := (he x).mp h
      have hv : w = v := (Three.halves d).injective (Three.Tensor.unique_cell hx hxw)
      exact hv ▸ hw
    · exact fun h => (he x).mpr ⟨v,h,(Three.half V v).core_subset hx⟩
  simp only [Set.indicator, hx', booleanValue]

/-- The selection with a strict lower cut is the one used in the packing theorem. -/
lemma pick_eq (f : Point d → ℝ) (s : ℝ) (V : JohnNirenberg.Cube d) :
    booleanValue (largeChildren f s (box V)) = Three.pick V f s := by
  funext v
  simp [booleanValue, largeChildren, child_eq, avg_box, Three.pick, margin, Three.L]
  apply if_congr <;> rfl

/-- The constants of the three levels are identical in both conventions. -/
lemma shift_eq {m : ℕ} (hm : m ∈ levels) : shift m = Three.shift m := by
  simp [levels] at hm
  rcases hm with rfl | rfl | rfl <;> norm_num [shift, height, margin, delta, Three.shift, Three.L]

/-- The level-set restriction is intersection with the original cube. -/
lemma level_eq (f : Point d → ℝ) (s : ℝ) {m : ℕ} (hm : m ∈ levels) :
    levelSet f s m = (unitBox d).carrier ∩ Three.level f s m := by
  rw [levelSet, unit_eq, region_box]
  simp only [threshold, shift_eq hm] <;> rfl

/-- The three integer levels belong to the interval used in the finite estimates. -/
lemma level_bounds {m : ℕ} (hm : m ∈ levels) : 19 ≤ m ∧ m ≤ 21 := by
  simp [levels] at hm
  omega

/-- Proposition 2.1. Distinct parents may overlap. -/
theorem proposition_2_1 (d : ℕ) (hd : 1 ≤ d) (f : Point d → ℝ) (hf : Normalized f)
    (s : ℝ) (hs : shift 21 ≤ s) (P : Finset (Cube d))
    (hP : ∀ U ∈ P, Grid 2 (rootCube d) U ∧ avg U f ≤ threshold s 21) :
    (∑ U ∈ P, vol (chosen U (largeChildren f s U))) ≤
      (2 : ℝ) ^ (-(3 : ℝ) / 8) *
        ((3 : ℝ) / 4 * vol (levelSet f s 19) + (3 : ℝ) / 16 * vol (levelSet f s 20) +
          (1 : ℝ) / 16 * vol (levelSet f s 21)) := by
  obtain ⟨F,hF,hm,he⟩ := family P fun U hu => (hP U hu).1
  have h21 := shift_eq (m := 21) (by decide)
  have hlow (V) (hv : V ∈ F) : mean V f ≤ s - Three.shift 21 := by
    simpa only [avg_box, threshold, h21] using (hP _ (hm V hv)).2
  have hvol (V : JohnNirenberg.Cube d) :
      vol (chosen (box V) (largeChildren f s (box V))) = Three.selected f s V := by
    rw [Three.selected_eq, ← pick_eq, ← density_eq, density, region_box]
    exact (div_mul_cancel₀ _ V.real_pos.ne').symm
  rw [he (fun U => vol (chosen U (largeChildren f s U))), level_eq f s (m := 19) (by decide), level_eq f s (m := 20) (by decide),
    level_eq f s (m := 21) (by decide)]
  simp_rw [hvol]
  rw [neg_div]
  exact PaperV2.arbitrary_packing (normalized_box hf) s (h21 ▸ hs) F hF hlow

/-- The normalized coordinate of the i-th side in the ball description. -/
lemma loc_eq (V : JohnNirenberg.Cube d) (x : Point d) (i : Fin d) :
    (x i - (box V).1 i) / (box V).2 = Three.Tensor.loc V x i := by
  dsimp only [box, Three.Tensor.loc]
  ring

/-- Reading one ternary digit leaves only the central interval to be rescaled. -/
lemma state_succ (V : JohnNirenberg.Cube d) (x : Point d) (j : ℕ) :
    state (box V) x (j+1) = Masks.merge (Three.read V x)
      (state (box (Three.tile V (Three.read V x))) x j) := by
  funext i
  let t := Three.Tensor.loc V x i
  have hr : Three.read V x i =
      if t < 1/3 then some false else if 2/3 ≤ t then some true else none := by
    have hp := V.pos
    have hl : t < 1/3 ↔ x i < V.center i - V.radius/3 := by
      dsimp [t, Three.Tensor.loc]
      rw [div_lt_iff₀ (by positivity)]
      constructor <;> intro h <;> linarith
    have hu : 2/3 ≤ t ↔ V.center i + V.radius/3 ≤ x i := by
      dsimp [t, Three.Tensor.loc]
      rw [le_div_iff₀ (by positivity)]
      constructor <;> intro h <;> linarith
    simp only [Three.read, hl, hu] <;> split_ifs <;> rfl
  have ht : Three.Tensor.loc (Three.tile V (Three.read V x)) x i =
      3*t - (Three.triIndex (Three.read V x i)).val := by
    rw [Three.tile, Three.Tensor.loc_child]
    norm_num [Three.thirds, t]
  have hw : 1 / (3:ℝ)^j ≤ 1 := by
    simpa using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 3))
  have h0 : 0 < 1 / (3:ℝ)^j := by positivity
  have hw' : 1 / (3:ℝ)^(j+1) = (1 / (3:ℝ)^j) / 3 := by rw [pow_succ, div_div]
  simp only [state, loc_eq, Masks.merge, ht, hw']
  change (if t < (1 - (1 / (3:ℝ)^j) / 3) / 2 then some false
          else if (1 + (1 / (3:ℝ)^j) / 3) / 2 ≤ t then some true else none) = _
  by_cases h : t < 1/3
  · rw [hr, if_pos h, if_pos (show t < (1 - (1 / (3:ℝ)^j) / 3) / 2 by linarith)] <;> rfl
  by_cases h' : 2/3 ≤ t
  · rw [hr, if_neg h, if_pos h', if_neg (show ¬t < (1 - (1 / (3:ℝ)^j) / 3) / 2 by linarith),
      if_pos (show (1 + (1 / (3:ℝ)^j) / 3) / 2 ≤ t by linarith)] <;> rfl
  have hl : 3*t-1 < (1 - 1 / (3:ℝ)^j) / 2 ↔ t < (1 - (1 / (3:ℝ)^j) / 3) / 2 := by
    constructor <;> intro h₁ <;> linarith
  have hu : (1 + 1 / (3:ℝ)^j) / 2 ≤ 3*t-1 ↔ (1 + (1 / (3:ℝ)^j) / 3) / 2 ≤ t := by
    constructor <;> intro h₁ <;> linarith
  rw [hr, if_neg h, if_neg h']
  simp only [one_div] at hl hu
  norm_num [Three.triIndex] <;> simp only [hl, hu] <;> split_ifs <;> rfl

/-- A history starts at m and follows the finite word one digit at a time. -/
def Follows {n : ℕ} (a : ℕ → Letters d) (m : Letters d) (w : Three.Path d n) : Prop :=
  a 0 = m ∧ ∀ j : Fin n, a (j.val+1) = Masks.merge (a j.val) (w j)

/-- On half-open coordinates the ternary word generates the prescribed geometric states. -/
lemma follows_word {V : JohnNirenberg.Cube d} {x : Point d}
    (hx : ∀ i, Three.Tensor.loc V x i ∈ Set.Ico (0:ℝ) 1) (n : ℕ) :
    Follows (state (box V) x) (Masks.hidden d) (Three.word V n x) := by
  have h0 {U : JohnNirenberg.Cube d} (h : ∀ i, Three.Tensor.loc U x i ∈ Set.Ico (0:ℝ) 1) :
      state (box U) x 0 = Masks.hidden d := by
    funext i
    norm_num [state, loc_eq, not_lt.mpr (h i).1, not_le.mpr (h i).2, Masks.hidden]
  refine ⟨h0 hx, ?_⟩
  induction n generalizing V with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, state_succ, h0 hx, h0 (Three.Tensor.loc_read hx),
        Three.word, Fin.cons_zero, Masks.merge_hidden]
      funext i
      simp only [Masks.merge, Masks.hidden]
      cases Three.read V x i <;> rfl
    | succ j =>
      have ht := ih (Three.Tensor.loc_read hx) j
      simp only [Fin.val_succ, Three.word, Fin.cons_succ]
      rw [state_succ V x (j.val+1), state_succ V x j.val, ht, Masks.merge_assoc]

/-- Forgetting the first letter also drops the initial state. -/
lemma follows_tail {n : ℕ} {a : ℕ → Letters d} {m : Letters d} {w : Three.Path d (n+1)}
    (h : Follows a m w) :
    Follows (fun j => a (j+1)) (Masks.merge m (w 0)) (Fin.tail w) := by
  refine ⟨?_, fun j => h.2 j.succ⟩
  simpa only [Fin.val_zero, h.1] using h.2 0

/-- Accumulation along a history is the recursive finite-word total. -/
lemma history_sum {n : ℕ} {a : ℕ → Letters d} {m : Letters d} {w : Three.Path d n}
    (h : Follows a m w) (z : Letters d → ℝ) :
    (∑ j ∈ Finset.range n, z (a j)) = Three.total z n m w := by
  induction n generalizing a m with
  | zero => simp [Three.total]
  | succ n ih =>
    rw [Finset.sum_range_succ', Three.total, add_comm, h.1, ih (follows_tail h)]

/-- For a fixed sign and one-based discovery time, overwrite precisely the corresponding letters. -/
lemma follows_hold {n : ℕ} {a : ℕ → Letters d} {w : Three.Path d n}
    (h : Follows a (Masks.hidden d) w) (i : Fin d) (e : Bool) (j : ℕ) :
    Follows (fun l => Function.update (a l) i (if j+1 ≤ l then some e else none))
      (Masks.hidden d) (Three.hold w i e j) := by
  constructor
  · funext l
    by_cases hl : l = i <;> simp [hl, h.1, Masks.hidden]
  intro t
  funext l
  by_cases hl : l = i
  · subst l
    simp only [Masks.merge, Three.hold, Function.update_self, Nat.add_le_add_iff_right]
    split_ifs <;> first | rfl | omega
  · simp only [h.2 t, Masks.merge, Three.hold, Function.update_of_ne hl]

/-- The pointwise full test is the finite-word exponential function. -/
lemma test_eq {n : ℕ} {a : ℕ → Letters d} {w : Three.Path d n}
    (h : Follows a (Masks.hidden d) w) (u : Selection d) :
    testValue u n a = Three.G (booleanValue u) n w := by
  simp only [testValue, totalLoss, loss_eq, history_sum h, rho_eq, neg_mul, Three.G,
    Three.gain, Three.damp]

/-- The retained loss uses the same comparison at the exact cutoff, including equality. -/
lemma retained_eq {n : ℕ} {a : ℕ → Letters d} {w : Three.Path d n}
    (h : Follows a (Masks.hidden d) w) (u : Selection d) (m : ℕ) :
    retained u n m a =
      Three.total (Three.kept (booleanValue u) (Three.δ m)) n (Masks.hidden d) w := by
  rw [← history_sum h]
  simp only [retained, localDensity, restricted_eq, loss_eq, delta, Three.kept, Three.δ]
  apply Finset.sum_congr rfl
  intro j _
  apply if_congr <;> rfl

/-- An expectation on the finite word space equals the original Lebesgue average. -/
lemma history_mean (V : JohnNirenberg.Cube d) (n : ℕ)
    (g : Point d → ℝ) (F : Three.Path d n → ℝ)
    (he : ∀ x, Follows (state (box V) x) (Masks.hidden d) (Three.word V n x) →
      g x = F (Three.word V n x)) : avg (box V) g = (Three.paths d n).avg F := by
  rw [avg_box, ← Three.mean_word V F]
  exact mean_congr fun x hx => he x (follows_word (Three.Tensor.loc_mem hx) n)

/-- Mean of the truncated loss. -/
lemma mean_retained (V : JohnNirenberg.Cube d) (u : Selection d) (n m : ℕ) :
    avg (box V) (fun x => retained u n m (state (box V) x)) =
      Masks.acc n (Three.kept (booleanValue u) (Three.δ m)) (Masks.hidden d) := by
  rw [← Three.mean_total]
  exact history_mean V n _ _ fun _ h => retained_eq h u m

/-- Mean of the truncated exponential test. -/
lemma mean_test (V : JohnNirenberg.Cube d) (u : Selection d) (n m : ℕ) :
    avg (box V) (fun x => retainedTest u n m (state (box V) x)) =
      Three.retained (booleanValue u) n m := by
  unfold Three.retained Three.pathMean
  apply history_mean V n
  intro x h
  simp only [retainedTest, retained_eq h, rho_eq, neg_mul, Three.gain, Three.damp]

/-- The uncentered test has the same mean before and after coding. -/
lemma mean_full (V : JohnNirenberg.Cube d) (u : Selection d) (n : ℕ) :
    avg (box V) (fun x => testValue u n (state (box V) x)) =
      (Three.paths d n).avg (Three.G (booleanValue u) n) :=
  history_mean V n _ _ fun _ h => test_eq h u

/-- Equality of the centered functions holds globally outside a null set of faces. -/
lemma centered_ae (V : JohnNirenberg.Cube d) (u : Selection d) (n : ℕ) :
    centered (box V) u n =ᵐ[volume] Three.W V (booleanValue u) n := by
  filter_upwards [V.core_ae] with x hx
  by_cases h : x ∈ V.carrier
  · have hc : x ∈ V.core := (show x ∈ V.core ↔ x ∈ V.carrier from hx).mpr h
    rw [centered, region_box, if_pos h, mean_full, Three.W, Three.centered, Set.indicator_of_mem h,
      test_eq (follows_word (Three.Tensor.loc_mem hc) n)]
  · rw [centered, region_box, if_neg h, Three.W, Three.centered, Set.indicator_of_notMem h]

/-- Changing from one-based time to the zero-based digit index. -/
lemma one_based (n : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 n, g j) = ∑ j : Fin n, g (j.val+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => g (j+1))]
  symm
  refine Finset.sum_bij (fun j _ => j+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ h
    omega
  · intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
    exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Integrating a pinned slice over the whole parent automatically integrates out coordinate i. -/
lemma jump_mean (V : JohnNirenberg.Cube d) (u : Selection d) (n : ℕ) (i : Fin d)
    (e : Bool) (j : ℕ) :
    avg (box V) (fun x => (slice (box V) u n i e (j+1) x -
      slice (box V) u n i e (j+1+1) x)^2) =
    (Three.paths d n).avg (fun w =>
      Three.jumpSq (booleanValue u) (Masks.hidden d) w i e j) := by
  apply history_mean V n
  intro x h
  unfold slice Three.jumpSq
  rw [test_eq (follows_hold h i e j), test_eq (follows_hold h i e (j+1))] <;> rfl

/-- The finite law sums the full jump functional with its exact geometric weights. -/
lemma jumps_eq (V : JohnNirenberg.Cube d) (u : Selection d) (n : ℕ) :
    jumps (box V) u n = Three.jumpEnergy (booleanValue u) n (Masks.hidden d) := by
  unfold jumps Three.jumpEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [one_based]
  unfold Three.edge Three.edgeSum
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Law.avg_sum, Law.avg_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool, jump_mean, jump_mean, Law.avg_smul, Law.avg_smul,
    div_pow, one_pow]
  ring

/-- The full second moment, including the jump term. -/
lemma energy_eq (V : JohnNirenberg.Cube d) (u : Selection d) (n : ℕ) :
    energy (box V) u n = Three.energy (booleanValue u) n (Masks.hidden d) := by
  rw [energy, Three.energy, jumps_eq]
  refine congrArg₂ (· + ·) ?_ rfl
  exact history_mean V n _ (fun w => Three.G (booleanValue u) n w ^ 2)
    (fun x h => congrArg (fun z : ℝ => z^2) (test_eq h u))

/-- The explicit three-point weighted sum. -/
lemma weights (f : ℕ → ℝ) :
    (∑ m ∈ levels, weight m * f m) = f 19 / 2 + f 20 / 4 + f 21 / 4 := by
  norm_num [levels, weight, Finset.sum_insert]
  <;> ring

/-- Proposition 3.1. The empty selection is allowed. -/
theorem proposition_3_1 (d : ℕ) (hd : 1 ≤ d) (U : Cube d) (hU : Grid 2 (rootCube d) U)
    (u : Selection d) (ha : density U u ≤ b) (n : ℕ) (hn : LongEnough d n) :
    (((1 : ℝ) - 1 / 2 ^ 5) / 3) * density U u ≤
      ∑ m ∈ levels, weight m * avg U (fun x => retained u n m (state U x)) := by
  rw [unit_eq] at hU
  obtain ⟨V, _, rfl⟩ := decode hU
  rw [density_eq, b_eq] at ha
  have ht : Three.Enough d n := by
    unfold LongEnough at hn
    rw [Three.Enough, Three.slack, div_pow, div_pow, one_pow, one_pow,
      mul_comm ((1:ℝ) / 3 ^ n), ← mul_div_assoc, mul_one]
    exact hn
  rw [density_eq, weights]
  simp_rw [mean_retained]
  exact Three.mass ht (boolean_input u) ha

/-- Proposition 3.2. The horizon is arbitrary, and the weighted error bound is strict. -/
theorem proposition_3_2 (d : ℕ) (hd : 1 ≤ d) (U : Cube d) (hU : Grid 2 (rootCube d) U)
    (u : Selection d) (n : ℕ) :
    (∀ m ∈ levels, energy U u n ≤ 2 * avg U (fun x => retainedTest u n m (state U x)) -
      D₀ / b * avg U (fun x => retained u n m (state U x)) + errorTerm m * density U u / b) ∧
    (∑ m ∈ levels, weight m * errorTerm m) < (1 : ℝ) / 2 ^ 8 := by
  rw [unit_eq] at hU
  obtain ⟨V, _, rfl⟩ := decode hU
  have he (m : ℕ) : errorTerm m = Three.error m := by
    simp only [errorTerm, k, b_eq, delta, eta, Three.error, Three.k, Three.δ, Three.η]
  constructor
  · intro m hm
    rw [energy_eq, mean_test, mean_retained, he, density_eq, D₀, k, b_eq]
    have h := Three.parent_energy (boolean_input u) (i := m)
      (le_trans (by decide : 17 ≤ 19) (level_bounds hm).1) n (Masks.hidden d)
    rw [Masks.project_hidden_all] at h
    exact h
  · rw [weights]
    simp_rw [he]
    exact PaperV2.weighted_error_strict

/-- Proposition 3.3. One common horizon, with arbitrary selections at distinct parents. -/
theorem proposition_3_3 (d : ℕ) (hd : 1 ≤ d) (P : Finset (Cube d))
    (hP : ∀ U ∈ P, Grid 2 (rootCube d) U) (u : Cube d → Selection d) (n : ℕ) :
    (∫ x in region (rootCube d), (∑ U ∈ P, centered U (u U) n x) ^ 2) ≤
      (7 + Real.sqrt 2) * ∑ U ∈ P, vol (region U) * energy U (u U) n := by
  obtain ⟨F,hF,_,he⟩ := family P hP
  have h := (PaperV2.arbitrary_tensor (unitBox d) F hF
    (fun V => booleanValue (u (box V))) n).2
  have ha : ∀ᵐ x ∂volume, ∀ V ∈ F, centered (box V) (u (box V)) n x =
      Three.W V (booleanValue (u (box V))) n x :=
    (ae_ball_iff F.countable_toSet).mpr (fun V _ => centered_ae V _ n)
  rw [unit_eq, region_box, he (fun U => vol (region U) * energy U (u U) n)]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.trans_eq ?_)
  · filter_upwards [ae_restrict_of_ae ha] with x hx
    rw [he (fun U => centered U (u U) n x), Finset.sum_congr rfl hx]
  · change Three.K * _ = Three.K * _
    apply congrArg (Three.K * ·)
    apply Finset.sum_congr rfl
    intro V _
    rw [region_box, energy_eq, mul_comm] <;> rfl

/-- Lemma 3.4. Use the selection in Section 2 and the common horizon in (3.2). -/
theorem lemma_3_4 (d : ℕ) (hd : 1 ≤ d) (f : Point d → ℝ) (hf : Normalized f)
    (s : ℝ) (hs : shift 21 ≤ s) (U : Cube d) (hU : Grid 2 (rootCube d) U)
    (hu : avg U f ≤ threshold s 21) (n : ℕ) (hn : LongEnough d n)
    (m : ℕ) (hm : m ∈ levels) :
    let u := largeChildren f s U
    avg U (fun x => retainedTest u n m (state U x)) -
      3 * k / (2 * margin) * (density U u / b) ≤
        (∫ x in levelSet f s m, centered U u n x) / vol (region U) := by
  rw [unit_eq] at hU
  obtain ⟨V,hv,rfl⟩ := decode hU
  rw [avg_box, threshold, shift_eq (m := 21) (by decide)] at hu
  have hnorm := normalized_box hf
  have h := Three.pairing_lower hnorm hv.subset hu (level_bounds hm) n
  have ha := Three.measurable_level hnorm.integrable s m
  rw [Three.selected_eq, Three.pairing, integral_indicator₀ ha,
    Measure.restrict_restrict₀ ha, Set.inter_comm, Three.weight] at h
  dsimp only
  rw [mean_test, density_eq, level_eq f s hm, region_box,
    integral_congr_ae (ae_restrict_of_ae (centered_ae V (largeChildren f s (box V)) n)),
    pick_eq, k, b_eq]
  apply (le_div_iff₀ V.real_pos).mpr
  change (Three.retained _ _ _ - 3 * Three.k / (2 * Three.L) *
    (Masks.density (Three.pick V f s) / Three.b)) * volume.real V.carrier ≤ _
  apply le_trans _ h
  exact le_of_eq (by ring)

/-- The observed clipped moment is the finite-law norm at the same exponent. -/
lemma clip_eq (u : Signs d → ℝ) (s : Set.Icc (0:ℝ) 1) (c p : ℝ) :
    clippedNorm u s.val c p =
      ((Masks.letter s).tensor d).lp p (fun a => Masks.clip c (Masks.project u a)) := by
  rw [clippedNorm, observe_eq]
  simp only [restricted_eq, Law.lp, Masks.clip]

/-- Lemma 4.1. The number of initially free signs can be zero. -/
theorem lemma_4_1 (d : ℕ) (u : Signs d → ℝ) (hu : ∀ v, 0 ≤ u v)
    (σ s t q : ℝ) (hσ : 0 ≤ σ) (hs : 1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hq : 1 < q) (hq' : q ≤ 3 / 2) :
    clippedNorm u s σ q ≤ clippedNorm u t σ (1 + s / t * (q - 1)) := by
  let S : Set.Icc (0:ℝ) 1 := ⟨s, by constructor <;> linarith⟩
  let T : Set.Icc (0:ℝ) 1 := ⟨t, by constructor <;> linarith⟩
  change clippedNorm u S.val σ q ≤ clippedNorm u T.val σ (1 + S.val / T.val * (q - 1))
  rw [clip_eq u S, clip_eq u T]
  exact Masks.Change.norm_bound ⟨hs, hst, hq, hq', rfl⟩ σ u

/-- The small parameter is the square root of two to the power minus nine. -/
lemma eps_eq : epsilon = Mesh.ε := by
  unfold epsilon Mesh.ε
  rw [one_div ((2:ℝ)^9), Real.inv_rpow (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  norm_num

/-- The power formulation of the Boolean moment profile. -/
lemma phi_eq (x : ℝ) : phi x = Mesh.Φ x := by
  rw [phi, eps_eq, Real.sqrt_eq_rpow] <;> rfl

/-- Lemma 4.2. -/
theorem lemma_4_2 (d : ℕ) (u : Selection d) :
    observe (1 / 4) (fun a => localDensity u a ^ ((13 : ℝ) / 9)) ≤ phi (signMean u) := by
  change observe Masks.quarter.val _ ≤ _
  rw [phi_eq, signMean, fair_avg_eq, observe_eq Masks.quarter]
  simp only [localDensity, restricted_eq]
  exact Masks.boolean_moment (boolean_input u)

/-- Lemma 5.1. The multiplier c₀ applies to the sum of the two terms in (5.4). -/
theorem lemma_5_1 (A t x : ℝ) (hA : 0 < A) (hA' : A ≤ 7 / 8) (ht : 0 < t)
    (ht' : t ≤ A ^ 2 / 2 ^ 15) (hσ : sigma ≤ A ^ 2 / (3 * 2 ^ 11))
    (hx : beta * t ≤ x) (hx' : x ≤ 1) :
    phi x ≤ ((1 : ℝ) + 1 / 2 ^ 10) * (tangentC A * A ^ ((3 : ℝ) / 5) * (x - t) +
      tangentD A * A ^ (-(2 : ℝ) / 5) * (max (x - sigma) 0) ^ ((3 : ℝ) / 2)) := by
  rw [phi_eq, tangentC, tangentD, eps_eq]
  exact PaperV2.tangent_literal ht hA hA' ht' hσ hx' hx

/-- The last transition of a path of length j+1, retaining both consecutive states. -/
def lastPair (g : Letters d → Letters d → ℝ) :
    (j : ℕ) → Letters d → Three.Path d (j+1) → ℝ
  | 0, a, w => g a (Masks.merge a (w 0))
  | j+1, a, w => lastPair g j (Masks.merge a (w 0)) (Fin.tail w)

/-- Both entries of the crossing use the same point of the parent. -/
lemma pair_eq (g : Letters d → Letters d → ℝ) {j : ℕ} {a : ℕ → Letters d}
    {m : Letters d} {w : Three.Path d (j+1)} (h : Follows a m w) :
    g (a j) (a (j+1)) = lastPair g j m w := by
  induction j generalizing m a with
  | zero =>
    have h0 := h.2 0
    simp only [Fin.val_zero, h.1] at h0
    rw [lastPair, h0, h.1]
  | succ j ih => exact ih (follows_tail h)

/-- The average of the j-th transition. -/
def transition (g : Letters d → Letters d → ℝ) (j : ℕ) (m : Letters d) :=
  (Three.paths d (j+1)).avg (lastPair g j m)

/-- Integrate out the first letter, including when the transition is immediate. -/
lemma transition_zero (g : Letters d → Letters d → ℝ) (m : Letters d) :
    transition g 0 m = Masks.observe Masks.reveal (g m) m := by
  rw [transition, Three.paths, Law.tensor_cons]
  simp only [Law.tensor_zero, lastPair, Fin.cons_zero, Masks.observe]

/-- Later transitions restart at the merged state. -/
lemma transition_succ (g : Letters d → Letters d → ℝ) (j : ℕ) (m : Letters d) :
    transition g (j+1) m = Masks.observe Masks.reveal (transition g j) m := by
  rw [transition, Three.paths, Law.tensor_cons]
  simp only [lastPair, Fin.cons_zero, Fin.tail_cons, Masks.observe, transition, Three.paths]

/-- Sum of the fully coupled crossing moments equals the accumulated one-step cost. -/
lemma transition_sum (g : Letters d → Letters d → ℝ) (n : ℕ) (m : Letters d) :
    (∑ j ∈ Finset.range n, transition g j m) =
      Masks.acc n (fun a => Masks.observe Masks.reveal (g a) a) m := by
  induction n generalizing m with
  | zero => simp [Masks.acc]
  | succ n ih =>
    rw [Finset.sum_range_succ', add_comm, transition_zero, Masks.acc, ← funext ih]
    congr 1
    simp only [transition_succ, Masks.observe, Law.avg, Finset.mul_sum]
    rw [Finset.sum_comm]

/-- Lemma 5.2 under the Section 5 normalization 0 < a ≤ b. -/
theorem lemma_5_2 (d : ℕ) (hd : 1 ≤ d) (U : Cube d) (hU : Grid 2 (rootCube d) U)
    (u : Selection d) (ha : 0 < density U u) (ha' : density U u ≤ b)
    (N : ℕ) (hN : 1 ≤ N) (m : ℕ) (hm : m ∈ levels) :
    crossingMoment U u N (delta m) ≤ gridBound m := by
  rw [unit_eq] at hU
  obtain ⟨V, _, rfl⟩ := decode hU
  let g := fun a z : Letters d => if localDensity u a ≤ delta m then
    (max (localDensity u z - sigma) 0) ^ ((3:ℝ)/2) else 0
  have he (j : ℕ) :
      avg (box V) (fun x => g (state (box V) x j) (state (box V) x (j+1))) =
      transition g j (Masks.hidden d) :=
    history_mean V (j+1) _ (lastPair g j (Masks.hidden d)) fun _ h => pair_eq g h
  have hf : (fun a => Masks.observe Masks.reveal (g a) a) =
      Three.flow (booleanValue u) (Three.δ m) Three.σ (3/2) := by
    funext a
    by_cases h : localDensity u a ≤ delta m
    · simp only [g, if_pos h]
      simp only [localDensity, restricted_eq, delta] at h ⊢
      change Masks.project (booleanValue u) a ≤ Three.δ m at h
      rw [Three.flow, if_pos h] <;> rfl
    · simp only [g, if_neg h, Masks.obs_const]
      simp only [localDensity, restricted_eq, delta] at h
      change ¬Masks.project (booleanValue u) a ≤ Three.δ m at h
      rw [Three.flow, if_neg h]
  unfold crossingMoment
  apply (div_le_iff₀ ha).mpr
  change (∑ j ∈ Finset.range N, avg (box V)
    (fun x => g (state (box V) x j) (state (box V) x (j+1)))) ≤ _
  simp_rw [he]
  rw [transition_sum, hf, density_eq]
  exact PaperV2.flow_literal _ (boolean_input u) m N (level_bounds hm)

/-- Lemma 6.1. Both inequalities hold including zeros, with 0 log 0 = 0. -/
theorem lemma_6_1 (x y c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (ht : x + y + c = 3) (hs : 2 ≤ x + y) (v : ℝ) (hv : 0 < v) :
    (x - 1) ^ 2 + (y - 1) ^ 2 ≤ 2 * (x * Real.log x + y * Real.log y + c * Real.log c) ∧
    (Real.exp (-v * x) - Real.exp (-v)) ^ 2 + (Real.exp (-v * y) - Real.exp (-v)) ^ 2 ≤
      1 / 2 * (1 - Real.exp (-v)) ^ 2 * (1 + Real.exp (-2 * v)) *
        ((x - 1) ^ 2 + (y - 1) ^ 2) := by
  exact PaperV2.triple_literal hx hy hc ht hs hv

/-- The explicit jump charge agrees also at zero under the real logarithm convention. -/
lemma jump_eq (z : ℝ) : jumpBound z = Three.charge z := by
  by_cases h : z = 0
  · simp [h, jumpBound, Three.charge]
  have he : Real.exp (-2 * (Three.ρ * z)) = (Three.damp z)^2 := by
    rw [Three.damp, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [jumpBound, if_neg h, rho_eq, b_eq, he, Three.charge, Three.gain, Three.damp]

/-- Lemma 6.2. -/
theorem lemma_6_2 (z : ℝ) (hz : 0 ≤ z) (hb : z ≤ b * (1 - b)) :
    let v := rho * z
    eta * jumpBound z + D₀ * ((1 - b) * (1 - Real.exp (-2 * v)) +
      z / b * Real.exp (-2 * v)) ≤ 1 - Real.exp (-2 * v) := by
  dsimp only
  rw [b_eq] at hb
  rw [jump_eq, rho_eq, D₀, k, b_eq, ← mul_assoc (-2:ℝ) Three.ρ z]
  have he : (Three.damp z)^2 = Real.exp (-2 * Three.ρ * z) := by
    rw [Three.damp, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← he]
  have hp := Three.b_pos.ne'
  change Three.η * Three.charge z + Three.D * _ ≤ _
  convert Three.scalar_energy (z := z) ⟨hz,hb⟩ using 1 <;> field_simp <;> ring

/-- Translating the cut also identifies the two decisions near the reset interval. -/
lemma credit_eq (c ξ p : ℝ) : coefficient c ξ p = Three.Tensor.credit c ξ p := by
  by_cases h : Near c
  · have hh : Three.Tensor.Near c := h
    simp [coefficient, Three.Tensor.credit, h, hh, eta, Three.η]
  · have hh : ¬Three.Tensor.Near c := h
    simp [coefficient, Three.Tensor.credit, h, hh, Three.Tensor.farBudget, cutVariance,
      Three.Tensor.V, Three.Tensor.τ]

/-- Updated weights after recentering a child. -/
lemma next_eq (c ξ : ℝ) (e : Bool) :
    nextWeight (Three.Tensor.refinePos c e) ξ = Three.Tensor.weightNext c ξ e := by
  by_cases h : Near (Three.Tensor.refinePos c e)
  · have hh : Three.Tensor.Near (Three.Tensor.refinePos c e) := h
    simp [nextWeight, Three.Tensor.weightNext, h, hh]
  · have hh : ¬Three.Tensor.Near (Three.Tensor.refinePos c e) := h
    simp [nextWeight, Three.Tensor.weightNext, h, hh, Three.Tensor.τ]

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
  constructor
  · intro hp
    have h := PaperV2.cut_literal c ξ p hξ.1 hξ.2 hp
    simp only [Three.Tensor.nextCredit, ← next_eq, Three.Tensor.refine_false,
      Three.Tensor.refine_true, ← credit_eq] at h
    exact h
  · intro h
    constructor <;> intro hp <;> exact h ⟨by linarith [hp.1], by linarith [hp.2]⟩


section ProductVariance

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Lemma 7.1. The family of functions is finite and all functions use the same product. -/
theorem lemma_7_1 (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (N : ℕ) (F : Fin N → (∀ i, X i) → ℝ) (hF : ∀ j, MemLp (F j) 2 (Measure.infinitePi μ))
    (ξ : Fin N → ι → ℝ) (hξ : ∀ j i, 1 ≤ ξ j i) (K : ℝ)
    (hK : ∀ i, (∑ j : Fin N, (ξ j i)⁻¹) ≤ K) :
    ProbabilityTheory.evariance (fun x => ∑ j : Fin N, F j x) (Measure.infinitePi μ) ≤
      ENNReal.ofReal K * ∑ j : Fin N, weightedVariance μ (F j) (ξ j) := by
  exact Product.weighted (K := K) (W := ξ) μ hξ (fun i => by simpa only [one_div] using hK i) F hF

end ProductVariance

end Q19
