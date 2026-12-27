module

public import Mathlib

/-! # Directional maximal operators in higher dimensions
Independent statements for Hexagon 2612.07154v2. The four main theorems and all
numbered lemmas, propositions and corollaries are stated against explicit models.
Rank variables store depth plus one in the extended natural numbers. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ContDiff

namespace PalomarR112

/-- The Euclidean ambient space with Lebesgue measure. -/
abbrev Vec (D : ℕ) := EuclideanSpace ℝ (Fin D)

/-- Real linear observations. -/
abbrev Form (D : ℕ) := Vec D →ₗ[ℝ] ℝ

variable {D m n : ℕ}

/-- A set of representatives on the unit sphere. -/
def UnitSet (S : Set (Vec D)) : Prop := ∀ u ∈ S, ‖u‖ = 1

/-- All nonzero vectors parallel to an allowed axis, with both orientations. -/
def parallelSet (S : Set (Vec D)) : Set (Vec D) :=
  {v | v ≠ 0 ∧ ∃ u ∈ S, ∃ a : ℝ, a • u = v}

/-- Each geometric axis is represented by its two unit vectors. -/
def CountableAxes (S : Set (Vec D)) : Prop :=
  {v ∈ parallelSet S | ‖v‖ = 1}.Countable

/-- A solid circular cylinder with a unit axis and a radius at most its length. -/
structure Tube (D : ℕ) where
  center : Vec D
  axis : Vec D
  length : ℝ
  radius : ℝ
  unit : ‖axis‖ = 1
  pos : 0 < radius
  thin : radius ≤ length

/-- Axial expansion by A about the midpoint, keeping the closed transverse disk. -/
def body (A : ℝ) (P : Tube D) : Set (Vec D) :=
  {x | ∃ t : ℝ, |t| ≤ A * P.length / 2 ∧
    ∃ v : Vec D, ⟪v, P.axis⟫_ℝ = 0 ∧ ‖v‖ ≤ P.radius ∧ x = P.center + t • P.axis + v}

/-- The union after a simultaneous axial expansion. -/
def tubes (F : Set (Tube D)) (A : ℝ) : Set (Vec D) := ⋃ P ∈ F, body A P

/-- The extended volume ratio allows an infinite numerator. -/
def gain (F : Set (Tube D)) (A : ℝ) : ℝ≥0∞ := volume (tubes F A) / volume (tubes F 1)

/-- The scale and measurability conditions of (1.2) for one family. -/
def Configuration (S : Set (Vec D)) (A δ : ℝ) (F : Set (Tube D)) : Prop :=
  (∀ P ∈ F, P.axis ∈ parallelSet S ∧ 1 ≤ P.length ∧ P.radius ≤ δ) ∧
  NullMeasurableSet (tubes F 1) volume ∧ NullMeasurableSet (tubes F A) volume ∧
  0 < volume (tubes F 1) ∧ volume (tubes F 1) < ⊤

/-- Existence of a finite family with the indicated lower bound for the ratio. -/
def Realizes (S : Set (Vec D)) (A δ b : ℝ) : Prop :=
  ∃ F : Set (Tube D), F.Finite ∧ Configuration S A δ F ∧ ENNReal.ofReal b ≤ gain F A

/-- Kakeya-type sets, optionally requiring finite witnesses at each stage. -/
def Kakeya (S : Set (Vec D)) (finiteOnly : Bool := false) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Antitone δ ∧
    Tendsto δ atTop (𝓝 0) ∧ ∃ F : ℕ → Set (Tube D),
    (∀ j, Configuration S A (δ j) (F j) ∧ (finiteOnly = true → (F j).Finite)) ∧
    Tendsto (fun j => gain (F j) A) atTop (𝓝 ⊤)

/-- Maximal centered averages over line segments in all allowed axes. -/
def lineMax (S : Set (Vec D)) (g : Vec D → ℝ≥0∞) (x : Vec D) : ℝ≥0∞ :=
  ⨆ u ∈ S, ⨆ (_ : u ≠ 0), ⨆ t : ℝ, ⨆ (_ : 0 < t),
    (∫⁻ s in Icc (-t) t, g (x + s • u)) / ENNReal.ofReal (2 * t)

/-- Uncentered averages over all allowed cylinders containing the test point. -/
def tubeMax (S : Set (Vec D)) (g : Vec D → ℝ≥0∞) (x : Vec D) : ℝ≥0∞ :=
  ⨆ P : Tube D, ⨆ (_ : P.axis ∈ parallelSet S), ⨆ (_ : x ∈ body 1 P),
    (∫⁻ y in body 1 P, g y) / volume (body 1 P)

/-- Centered ball maximal operator. -/
def ballMax (g : Vec D → ℝ≥0∞) (x : Vec D) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : 0 < r), (∫⁻ y in Metric.ball x r, g y) / volume (Metric.ball x r)

/-- The two operators in (1.1). -/
inductive Kind where
  | line
  | tube

/-- Apply the selected positive maximal operator. -/
def maximal (t : Kind) (S : Set (Vec D)) (g : Vec D → ℝ≥0∞) : Vec D → ℝ≥0∞ :=
  match t with
  | .line => lineMax S g
  | .tube => tubeMax S g

/-- Uniform restricted weak type on all finite subfamilies, including the case p = 1. -/
def Restricted (t : Kind) (S : Set (Vec D)) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ U ⊆ S, U.Finite → ∀ E : Set (Vec D),
    NullMeasurableSet E volume → 0 < volume E → volume E < ⊤ → ∀ α : ℝ, 0 < α →
    volume {x | ENNReal.ofReal α < maximal t U (E.indicator (fun _ => 1)) x} ≤
      ENNReal.ofReal ((C / α) ^ p) * volume E

/-- A strong estimate for the actual pointwise operator on a specified family. -/
def StrongAt (t : Kind) (S : Set (Vec D)) (p C : ℝ) : Prop :=
  ∀ f : Vec D → ℂ, MemLp f (ENNReal.ofReal p) volume →
    eLpNorm (maximal t S (fun x => ‖f x‖ₑ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-- The finite-subfamily convention of the introduction. -/
def Strong (t : Kind) (S : Set (Vec D)) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ U ⊆ S, U.Finite → StrongAt t U p C

/-- Condition (3) of the 2014 proposed equivalence. -/
def BothUnbounded (S : Set (Vec D)) : Prop := ∀ p : ℝ, 1 < p → ∀ t, ¬ Strong t S p

/-- Simultaneous estimate (1.8) for the full family and each finite subset. -/
def SumEstimate (S : Set (Vec D)) (p C : ℝ) : Prop :=
  ∀ U ⊆ S, (U = S ∨ U.Finite) → ∀ f : Vec D → ℂ, MemLp f (ENNReal.ofReal p) volume →
    eLpNorm (lineMax U (fun x => ‖f x‖ₑ)) (ENNReal.ofReal p) volume +
      eLpNorm (tubeMax U (fun x => ‖f x‖ₑ)) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-- Binary words of length n. -/
abbrev Word (n : ℕ) := Fin n → Fin 2

/-- The prefix preceding the digit in position i. -/
def wordPrefix (s : Word n) (i : Fin n) : List (Fin 2) := (List.ofFn s).take i.val

/-- Definition 1.1 with a specified leaf map and a common denominator. -/
def Tree (η : ℝ) (S : Set (Vec D)) (h : Form D) (u : Word n → Vec D) : Prop :=
  (∀ s, u s ∈ S ∧ h (u s) ≠ 0) ∧
    ∃ l : List (Fin 2) → Form D, ∀ s : Word n, ∀ i : Fin n,
      |l (wordPrefix s i) (u s) / h (u s) - ((s i).val : ℝ)| ≤ η

/-- Weight equals depth plus one, with zero for the empty supremum. -/
def weight (η : ℝ) (S : Set (Vec D)) (h : Form D) : ℕ∞ :=
  ⨆ j : ℕ, ⨆ u : Word j → Vec D, ⨆ (_ : Tree η S h u), ((j + 1 : ℕ) : ℕ∞)

/-- Adaptive rank plus one, taking the supremum over all common denominators. -/
def rankW (η : ℝ) (S : Set (Vec D)) : ℕ∞ := ⨆ h : Form D, weight η S h

/-- A scalar tree allows a separate affine rescaling at each proper prefix. -/
def ScalarTree (η : ℝ) (U : Set ℝ) (u : Word n → ℝ) : Prop :=
  (∀ s, u s ∈ U) ∧ ∃ a b : List (Fin 2) → ℝ, ∀ s : Word n, ∀ i : Fin n,
    |a (wordPrefix s i) * u s + b (wordPrefix s i) - ((s i).val : ℝ)| ≤ η

/-- Scalar depth plus one. -/
def scalarW (η : ℝ) (U : Set ℝ) : ℕ∞ :=
  ⨆ j : ℕ, ⨆ u : Word j → ℝ, ⨆ (_ : ScalarTree η U u), ((j + 1 : ℕ) : ℕ∞)

/-- Quotient values, deleting every zero of the denominator. -/
def ratios (S : Set (Vec D)) (L H : Form D) : Set ℝ :=
  {t | ∃ u ∈ S, H u ≠ 0 ∧ t = L u / H u}

/-- Fixed-observation rank plus one. -/
def fixedW (η : ℝ) (S : Set (Vec D)) : ℕ∞ :=
  ⨆ L : Form D, ⨆ H : Form D, scalarW η (ratios S L H)

/-- Integer depth sufficient for n refined levels when each band uses B parts. -/
def height (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => B * (height B j + 1)

/-- A cover by at most K subsets. Empty parts are allowed. -/
def Pieces {α : Type*} (K : ℕ) (S : Set α) (P : Set α → Prop) : Prop :=
  ∃ U : Fin K → Set α, (∀ i, U i ⊆ S ∧ P (U i)) ∧ ∀ x ∈ S, ∃ i, x ∈ U i

/-- Definition 2.1. Both endpoints of every open gap are division points, including
the limit of the controlling sequence. Points on the division set are retained. -/
def Lac (lam : ℝ) : ℕ → Set ℝ → Prop
  | 0, U => U.Subsingleton
  | q + 1, U =>
    ∃ a : ℝ, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 a) ∧
      (∀ j, |b (j + 1) - a| ≤ lam * |b j - a|) ∧
      let P := insert a (Set.range b)
      (∃ l ∈ P, ∃ r ∈ P, l < r ∧ U ⊆ Ioo l r) ∧
      ∀ l ∈ P, ∀ r ∈ P, l < r → Disjoint (Ioo l r) P → Lac lam q (U ∩ Ioo l r)

/-- Uniform annular order with one common upper bound for all branching numbers
and for the terminal cardinalities. -/
def Ann (K : ℕ) : ℕ → Set ℝ → Prop
  | 0, U => ∃ F : Finset ℝ, F.card ≤ K ∧ U ⊆ ↑F
  | q + 1, U => Pieces K U fun V => ∃ a : ℝ, ∀ j : ℤ,
      Ann K q {t ∈ V | (2 : ℝ) ^ j ≤ |t - a| ∧ |t - a| < 2 ^ (j + 1)}

/-- Complete-gap covers for bounded subsets of all quotient observations. -/
def RatioCover (S : Set (Vec D)) (q K : ℕ) (lam : ℝ) : Prop :=
  ∀ L H : Form D, ∀ U ⊆ ratios S L H, Bornology.IsBounded U → Pieces K U (Lac lam q)

/-- Unit-distance section of the positive cone with normal ν. -/
def sectionSet (S : Set (Vec D)) (ν : Vec D) : Set (Vec D) :=
  {x | ⟪ν, x⟫_ℝ = 1 ∧ ∃ u ∈ S, ∃ a : ℝ, 0 < a ∧ x = a • u}

/-- Complete-gap covers of section coordinates, uniform in every choice of chart. -/
def SectionAt (S : Set (Vec D)) (q K : ℕ) (lam : ℝ) : Prop :=
  ∀ ν e x₀ : Vec D, ‖ν‖ = 1 → ‖e‖ = 1 → ⟪e, ν⟫_ℝ = 0 → ⟪ν, x₀⟫_ℝ = 1 →
    ∀ U ⊆ sectionSet S ν, IsCompact (closure U) →
      Pieces K ((fun x => ⟪e, x - x₀⟫_ℝ) '' U) (Lac lam q)

/-- Existence of a single triple of cover parameters before any section is selected. -/
def SectionCover (S : Set (Vec D)) : Prop :=
  ∃ q K : ℕ, ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ SectionAt S q K lam

/-- Theorem A. Absolute cover size and gain constant, common to every dimension. -/
theorem counterexample :
    ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 3 ≤ D → ∃ S : Set (Vec D),
      UnitSet S ∧ S.Countable ∧ (∃! x, AccPt x (Filter.principal S)) ∧ RatioCover S 2 K (1 / 2) ∧
      Kakeya S true ∧ (∀ n : ℕ, 2 ≤ n →
        Realizes S 12 ((2 : ℝ) ^ n)⁻¹ (c * Real.log (n + 1 : ℝ))) ∧
      ∀ p : ℝ, 1 ≤ p → ∀ t, ¬ Restricted t S p := by
  sorry

/-- Theorem B. The four-way characterization, its uniform bound and tolerance invariance. -/
theorem characterization (D : ℕ) (hD : 2 ≤ D) :
    (∀ S : Set (Vec D), UnitSet S →
      (rankW (1 / 10) S < ⊤ ↔ ∃ p : ℝ, 1 ≤ p ∧ ∃ t, Restricted t S p) ∧
      (rankW (1 / 10) S < ⊤ ↔ ∀ p : ℝ, 1 < p → ∀ t, Strong t S p) ∧
      (rankW (1 / 10) S < ⊤ ↔ ¬ Kakeya S) ∧
      ∀ η : ℝ, 0 < η → η < 1 / 2 → (rankW η S < ⊤ ↔ rankW (1 / 10) S < ⊤)) ∧
    ∀ (R : ℕ) (p : ℝ), 1 < p → ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Vec D),
      UnitSet S → rankW (1 / 10) S ≤ (R : ℕ∞) + 1 → SumEstimate S p C := by
  sorry

/-- Theorem C. The recursive depth threshold and the direct accurate-tree alternative
both allow at most two to the power n axes, with one absolute gain constant. -/
theorem geometric_realization :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 2 ≤ D → ∀ S : Set (Vec D), 0 ∉ S →
    ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ n : ℕ, 2 ≤ n →
      let B := max 1 ⌈800 * (n : ℝ) * η / (1 - 2 * η)⌉₊
      ((height B n : ℕ∞) + 1 ≤ rankW η S ∨
        ∃ h : Form D, ∃ u : Word n → Vec D, Tree (1 / (400 * n : ℝ)) S h u) →
      ∀ δ : ℝ, 0 < δ → ∃ W : Finset (Vec D), (W : Set (Vec D)) ⊆ S ∧ W.card ≤ 2 ^ n ∧
        Realizes (W : Set (Vec D)) 12 δ (c * Real.log (n + 1 : ℝ)) := by
  sorry

/-- Theorem D. The constant is fixed before the set and works also on the full family. -/
theorem analytic_estimate (D R : ℕ) (hD : 2 ≤ D) (p η : ℝ)
    (hp : 1 < p) (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Vec D), 0 ∉ S → rankW η S ≤ (R : ℕ∞) + 1 →
      CountableAxes S ∧ SumEstimate S p C := by
  sorry

/-- Lemma 2.2. The section formula and the uniform passage from quotients to sections. -/
theorem coordinates_of_shadow (S : Set (Vec D)) (hD : 2 ≤ D) (hS : UnitSet S) :
    (∀ ν e x₀ : Vec D, ‖ν‖ = 1 → ‖e‖ = 1 → ⟪e, ν⟫_ℝ = 0 → ⟪ν, x₀⟫_ℝ = 1 →
      ∀ u ∈ S, ∀ a : ℝ, 0 < a → ⟪ν, a • u⟫_ℝ = 1 →
        0 < ⟪ν, u⟫_ℝ ∧ ⟪e, a • u - x₀⟫_ℝ = ⟪e, u⟫_ℝ / ⟪ν, u⟫_ℝ - ⟪e, x₀⟫_ℝ) ∧
    ∀ q K : ℕ, ∀ lam : ℝ, 0 < lam → lam < 1 → RatioCover S q K lam → SectionAt S q K lam := by
  sorry

/-- Real fractional linear image with the pole removed. -/
def mobius (a b c d : ℝ) (U : Set ℝ) : Set ℝ :=
  {y | ∃ x ∈ U, c * x + d ≠ 0 ∧ y = (a * x + b) / (c * x + d)}

/-- Lemma 2.3. Both conversions preserve the order. The choices of the new bounds
are uniform over the sets, and in the last clause over all coordinate changes. -/
theorem annular_and_gaps (q K : ℕ) :
    (∃ B : ℕ, ∀ U : Set ℝ, Ann K q U → ∀ V ⊆ U, Bornology.IsBounded V →
      Pieces B V (Lac (1 / 2) q)) ∧
    (∀ lam : ℝ, 0 < lam → lam < 1 → ∃ B : ℕ, ∀ U : Set ℝ,
      Pieces K U (Lac lam q) → Ann B q U) ∧
    (∀ U : Set ℝ, Ann K q U → ∀ V ⊆ U, Ann K q V) ∧
    (∀ N : ℕ, ∃ B : ℕ, ∀ U : Fin N → Set ℝ, (∀ i, Ann K q (U i)) → Ann B q (⋃ i, U i)) ∧
    ∃ B : ℕ, ∀ U : Set ℝ, Ann K q U → ∀ a b c d : ℝ, Ann B q (mobius a b c d U) := by
  sorry

/-- Section 3 permits any ordering within each block. -/
abbrev OrderingOfWords := ∀ n : ℕ, Word n ≃ Fin (2 ^ n)

/-- The common scale ratio. -/
def G : ℝ := 1000000

/-- The geometric scale G to the power minus j. -/
def scale (j : ℕ) := (G ^ j)⁻¹

/-- The index starts at one in block two. -/
def coord (o : OrderingOfWords) (s : Word n) := scale (2 ^ n - 4 + (o n s).val + 1)

/-- Smallest second coordinate of the block of length n, for n at least two. -/
def tau (n : ℕ) := scale (2 ^ (n + 1) - 4)

/-- Amplitude of the block, starting at G to the power minus one. -/
def amp (n : ℕ) := G⁻¹ * ∏ j ∈ Finset.Icc 3 n, (tau j / G ^ 2)

/-- Size of the kth digit, with k starting at one. -/
def delta (n k : ℕ) :=
  (amp n * scale n * tau n / G ^ 2) *
    ∏ j ∈ Finset.Ico 1 k, (scale j * tau n / G ^ 2)

/-- Sum of digit contributions strictly after level k in the one-based indexing. -/
def digitTail (o : OrderingOfWords) (s : Word n) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if k ≤ i.val then
    (↑(s i).val : ℝ) * delta n (i.val + 1) * (1 + scale (i.val + 1) * coord o s) else 0

/-- The third coordinate of a coded leaf. -/
def code (o : OrderingOfWords) (s : Word n) :=
  amp n * (1 + scale n * coord o s) + digitTail o s 0

/-- All coded pairs before normalization. -/
def leafPairs (o : OrderingOfWords) : Set (ℝ × ℝ) :=
  {p | ∃ n : ℕ, 2 ≤ n ∧ ∃ s : Word n, p = (coord o s, code o s)}

/-- The raw leaf in the first three coordinates, padded by zeros. -/
def raw (D : ℕ) (t z : ℝ) : Vec D :=
  WithLp.toLp 2 (fun i : Fin D => if i.val = 0 then 1 else if i.val = 1 then t
    else if i.val = 2 then z else 0)

/-- The specific direction family of Section 3. -/
def exampleSet (D : ℕ) (o : OrderingOfWords) : Set (Vec D) :=
  (fun p : ℝ × ℝ => ‖raw D p.1 p.2‖⁻¹ • raw D p.1 p.2) '' leafPairs o

/-- Proposition 3.1. The block estimates and the unique accumulation point. -/
theorem scale_estimates (D : ℕ) (hD : 3 ≤ D) (o : OrderingOfWords) :
    (∀ n : ℕ, 2 ≤ n →
      (∀ s : Word n, (∀ k : ℕ, k < n → |digitTail o s k| ≤ 3 * delta n (k + 1)) ∧
        amp n ≤ code o s ∧ code o s ≤ 2 * amp n) ∧
      (∀ k : ℕ, 1 ≤ k → k < n → delta n (k + 1) / tau n ≤ (G ^ 2)⁻¹ * delta n k) ∧
      amp (n + 1) / tau (n + 1) = (G ^ 2)⁻¹ * amp n) ∧
    ∀ x : Vec D, AccPt x (Filter.principal (exampleSet D o)) ↔ x = raw D 0 0 := by
  sorry

/-- Normal form of a fixed quotient on any group of leaves, omitting poles. -/
def observed (a b c d : ℝ) (U : Set (ℝ × ℝ)) : Set ℝ :=
  {v | ∃ p ∈ U, c + d * p.1 ≠ 0 ∧ v = (a + b * p.1 + p.2) / (c + d * p.1)}

/-- Lemma 3.A. The same order-one annular constants work in every admissible group. -/
theorem first_order :
    ∃ K : ℕ, ∀ o : OrderingOfWords, ∀ U ⊆ leafPairs o, ∀ a b c d C B : ℝ,
      (c ≠ 0 ∨ d ≠ 0) →
      let W := c * (b + B) - d * (a + C)
      W ≠ 0 → (∀ p ∈ U,
        |p.2 - C - B * p.1| * max |c| (|d| * p.1) ≤ |W| * p.1 / 4) →
      Ann K 1 (observed a b c d U) := by
  sorry

/-- Lemma 3.B. The groups share the affine reference and a uniform order-one bound.
Finite lists may be continued by empty groups. -/
theorem combine_groups (K : ℕ) :
    ∃ M : ℕ, ∀ o : OrderingOfWords, ∀ U : ℕ → Set (ℝ × ℝ), (∀ j, U j ⊆ leafPairs o) →
      ∀ a b c d C B : ℝ, (c ≠ 0 ∨ d ≠ 0) →
      (∀ j, Ann K 1 (observed a b c d (U j))) → ∀ Δ θ : ℕ → ℝ,
      (∀ j, 0 < Δ j ∧ 0 < θ j ∧ θ j ≤ 1 ∧ Δ (j + 1) / θ (j + 1) ≤ Δ j / G ^ 2) →
      (∀ j, ∀ p ∈ U j, θ j ≤ p.1 ∧ p.1 ≤ 1 ∧
        Δ j / 2 ≤ |p.2 - C - B * p.1| ∧ |p.2 - C - B * p.1| ≤ 2 * Δ j) →
      Ann M 2 (observed a b c d (⋃ j, U j)) := by
  sorry

/-- Corollary 3.2. The same set violates both reverse implications even for complete gaps. -/
theorem failure_of_2014 :
    ∃ K : ℕ, ∀ D : ℕ, 3 ≤ D → ∃ S : Set (Vec D),
      UnitSet S ∧ SectionAt S 2 K (1 / 2) ∧ Kakeya S ∧ BothUnbounded S := by
  sorry

/-- Lemma 4.1. The scalar rank bound is independent of the set in the family. -/
theorem scalar_depth_bound (q K : ℕ) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ N : ℕ, ∀ U : Set ℝ, Ann K q U → scalarW η U ≤ (N : ℕ∞) + 1 := by
  sorry

/-- Lemma 5.1. The coloring inequality includes empty sets and infinite ranks. -/
theorem weight_union (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) (h : Form D)
    (S T : Set (Vec D)) :
    weight η (S ∪ T) h ≤ weight η S h + weight η T h := by
  sorry

/-- Lemma 5.2 with the explicit depth of Remark 5.3, the same denominator and
leaves selected from the original witness. -/
theorem precision (η ε : ℝ) (he : 0 < ε) (heη : ε < η) (hη : η < 1 / 2)
    (n : ℕ) (S : Set (Vec D)) (h : Form D) :
    let B := max 1 ⌈2 * η / (ε * (1 - 2 * η))⌉₊
    ∀ N : ℕ, height B n ≤ N → ∀ u : Word N → Vec D, Tree η S h u →
      ∃ v : Word n → Vec D, Tree ε (Set.range u) h v := by
  sorry

/-- A list of forms that are nonzero throughout the given set. -/
def Eligible (S : Set (Vec D)) (h : Fin m → Form D) : Prop :=
  ∀ i, ∀ u ∈ S, h i u ≠ 0

/-- The closed annulus in a quotient chart. -/
def annulus (S : Set (Vec D)) (g h : Form D) (r : ℝ) :=
  {u ∈ S | r ≤ |g u / h u| ∧ |g u / h u| ≤ 2 * r}

/-- Lemma 6.1. One nonzero dual vector avoids all the relative intervals
simultaneously and gives the stated annular covering number. -/
theorem simultaneous_selection (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2)
    (S : Set (Vec D)) (hS : 0 ∉ S) (hm : 1 ≤ m) (hmD : m < D)
    (h : Fin m → Form D) (hel : Eligible S h) (H : Set (Set (Vec D)))
    (hH : ∀ T ∈ H, T.Finite ∧ T ⊆ S ∧ Submodule.span ℝ T = ⊤)
    (hsep : ∀ i, ¬ ∃ T₀ ∈ H, ∃ T₁ ∈ H, ∃ l : Form D,
      (∀ u ∈ T₀, |l u / h i u| ≤ η) ∧ (∀ u ∈ T₁, |l u / h i u - 1| ≤ η)) :
    ∃ g : Form D, g ≠ 0 ∧
      (∀ i, ∀ a : ℝ, a ≠ 0 → ∀ T ∈ H, ¬ T ⊆ {u | |g u / h i u - a| < η * |a| / 16}) ∧
      ∀ i, ∀ r : ℝ, 0 < r → Pieces (2 * ⌈128 / η⌉₊) (annulus S g (h i) r)
        (fun U => ∀ T ∈ H, ¬ T ⊆ U) := by
  sorry

/-- Corollary 6.2. The denominator whose rank drops may depend on the piece. -/
theorem rank_reduction (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2)
    (S : Set (Vec D)) (hS : 0 ∉ S) (hspan : Submodule.span ℝ S = ⊤)
    (hm : 1 ≤ m) (hmD : m < D) (h : Fin m → Form D) (hel : Eligible S h)
    (hr : ∀ i, weight η S (h i) < ⊤) :
    ∃ g : Form D, g ≠ 0 ∧ ∀ i, ∀ r : ℝ, 0 < r →
      Pieces (2 * ⌈128 / η⌉₊) (annulus S g (h i) r)
        (fun U => Submodule.span ℝ U ≠ ⊤ ∨ ∃ j, weight η U (h j) < weight η S (h j)) := by
  sorry

/-- A pair slice with exactly the half-open dyadic convention in Definition 6.3. -/
def slice (S : Set (Vec D)) (T : Vec D →ₗ[ℝ] Vec m) (i j : Fin m) (l : ℤ) :=
  {u ∈ S | T u i ≠ 0 ∧ (2 : ℝ) ^ l < |T u j / T u i| ∧ |T u j / T u i| ≤ 2 ^ (l + 1)}

/-- Definition 6.3. A basis on a containing subspace is represented by its linear
coordinate isomorphism, extended to the ambient space. The orthogonal version
requires that the restriction to the chosen subspace preserve Euclidean norms. -/
def Complexity (orthogonal : Bool) : ℕ → Set (Vec D) → Prop
  | 0, S => ∀ u ∈ S, ∀ v ∈ S, ∃ a : ℝ, a ≠ 0 ∧ v = a • u
  | b + 1, S =>
    (∃ U V : Set (Vec D), S = U ∪ V ∧ Complexity orthogonal b U ∧ Complexity orthogonal b V) ∨
    ∃ W : Submodule ℝ (Vec D), S ⊆ (W : Set (Vec D)) ∧ ∃ m : ℕ, 2 ≤ m ∧
      ∃ T : Vec D →ₗ[ℝ] Vec m, Function.Bijective (fun x : W => T x) ∧
        (orthogonal = true → ∀ x : W, ‖T x‖ = ‖x‖) ∧
        (∀ i, Complexity orthogonal b {u ∈ S | T u i = 0}) ∧
        ∀ i j : Fin m, i < j → ∀ l : ℤ, Complexity orthogonal b (slice S T i j l)

/-- Proposition 6.4. The complexity bound depends only on the dimension, rank and tolerance. -/
theorem bounded_complexity (D R : ℕ) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ b : ℕ, ∀ S : Set (Vec D), 0 ∉ S → rankW η S ≤ (R : ℕ∞) + 1 → Complexity false b S := by
  sorry

/-- The unit period used throughout Section 7. -/
abbrev PhaseCircle := AddCircle (1 : ℝ)

/-- Positivity of the chosen period. -/
local instance unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- An internal vertex consists of its depth and the preceding word. -/
abbrev Vertex (n : ℕ) := Σ i : Fin n, Word i.val

/-- Product of unit circles indexed by all internal vertices. -/
abbrev PhaseSpace (n : ℕ) := Vertex n → PhaseCircle

/-- Independent normalized Haar coordinates. -/
def phaseLaw (n : ℕ) : Measure (PhaseSpace n) :=
  Measure.pi (fun _ : Vertex n => AddCircle.haarAddCircle (T := 1))

/-- The vertex visited before a digit is read. -/
def nodeAt (s : Word n) (i : Fin n) : Vertex n :=
  ⟨i, fun j => s ⟨j.val, lt_trans j.isLt i.isLt⟩⟩

/-- The open circle arc for a given edge, shortened at both ends by e. -/
def arc (e : ℝ) (i : Fin 2) : Set PhaseCircle :=
  (fun t : ℝ => (t : PhaseCircle)) ''
    Ioo ((i.val : ℝ) / 2 + e) (((i.val : ℝ) + 1) / 2 - e)

/-- A surviving continuation below prefix v, imposing no tests on its ancestors. -/
def survives (n : ℕ) (v : List (Fin 2)) (e x : ℝ) : Set (PhaseSpace n) :=
  {U | ∃ s : Word n, (List.ofFn s).take v.length = v ∧
    ∀ i : Fin n, v.length ≤ i.val →
      U (nodeAt s i) - ((((s i).val : ℝ) * x : ℝ) : PhaseCircle) ∈ arc e (s i)}

/-- Probability that both outgoing edges at one vertex are open. -/
def overlap (e x : ℝ) : ℝ :=
  (AddCircle.haarAddCircle (T := 1)).real
    (arc e 0 ∩ {u | u - (x : PhaseCircle) ∈ arc e 1})

/-- Lemma 7.1. The parent probability from the two actual child continuation
probabilities and the exact overlap bounds in the early half-period. -/
theorem parent_survival (n : ℕ) (v : List (Fin 2)) (hv : v.length < n)
    (e x : ℝ) (he : 0 ≤ e) (he' : e < 1 / 4) :
    let A := (phaseLaw n).real (survives n (v ++ [0]) e x)
    let B := (phaseLaw n).real (survives n (v ++ [1]) e x)
    (phaseLaw n).real (survives n v e x) = (1 / 2 - 2 * e) * (A + B) - overlap e x * A * B ∧
    (0 < x → x < 1 / 2 → overlap 0 x = x ∧ 0 ≤ overlap e x ∧ overlap e x ≤ x) := by
  sorry

/-- Nonresonance of the transverse frequencies over the integers. -/
def Nonresonant (ξ : Vertex n → Vec m) : Prop :=
  ∀ k : Vertex n → ℤ, k ≠ 0 → (∑ v, (k v : ℝ) • ξ v) ≠ 0

/-- The phase coefficients from (7.2)–(7.4). Retain the numerator at each
internal vertex of the depth-n tree and use the same denominator as time.
The original transverse vectors are perturbed inside the open balls of (7.4). -/
def PhaseFromTree (a : Vertex n → ℝ) (ξ : Vertex n → Vec m) : Prop :=
  ∃ (S : Set (Vec (m + 1))) (u : Word n → Vec (m + 1))
    (h : Form (m + 1)) (l : Vertex n → Form (m + 1))
    (T : Vec (m + 1) ≃ₗ[ℝ] (ℝ × Vec m)) (ξ₀ : Vertex n → Vec m),
    0 ∉ S ∧ (∀ s, u s ∈ S ∧ h (u s) ≠ 0) ∧
    (∀ s : Word n, ∀ i : Fin n,
      |l (nodeAt s i) (u s) / h (u s) - ((s i).val : ℝ)| ≤ 1 / (400 * n : ℝ)) ∧
    (∀ z, (T z).1 = h z) ∧
    (∀ v, ∀ x : ℝ, ∀ y : Vec m, l v (T.symm (x, y)) = a v * x + ⟪ξ₀ v, y⟫_ℝ) ∧
    let w := fun s : Word n => (h (u s))⁻¹ • (T (u s)).2
    let W := ⨆ s : Word n, ‖w s‖
    ∀ v, ξ v ∈ Metric.ball (ξ₀ v) (1 / (400 * (n : ℝ) * (1 + W)))

/-- The joint phase map at fixed time x. -/
def phase (a : Vertex n → ℝ) (ξ : Vertex n → Vec m) (x : ℝ) (y : Vec m) : PhaseSpace n :=
  fun v => ((a v * x + ⟪ξ v, y⟫_ℝ : ℝ) : PhaseCircle)

/-- The open transverse cube of half-side R. -/
def box (m : ℕ) (R : ℝ) : Set (Vec m) := {y | ∀ j, |y j| < R}

/-- Lemma 7.3. Weak convergence tested by all continuous functions on the compact
torus, together with convergence on the actual accessibility events. -/
theorem phase_equidistribution (hm : 1 ≤ m) (hn : 2 ≤ n)
    (a : Vertex n → ℝ) (ξ : Vertex n → Vec m) (htree : PhaseFromTree a ξ)
    (hξ : Nonresonant ξ) (x : ℝ) :
    (∀ g : PhaseSpace n → ℝ, Continuous g →
      Tendsto (fun R => (∫ y in box m R, g (phase a ξ x y)) / volume.real (box m R))
        atTop (𝓝 (∫ U, g U ∂phaseLaw n))) ∧
    ∀ e : ℝ, 0 ≤ e → e < 1 / 4 →
      Tendsto (fun R => volume.real (box m R ∩ (phase a ξ x ⁻¹' survives n [] e x)) /
        volume.real (box m R)) atTop (𝓝 ((phaseLaw n).real (survives n [] e x))) := by
  sorry

/-- Lemma 7.4. Transporting a finite list of segment displacements by an arbitrary
invertible map and thickening them to finite families of circular cylinders. -/
theorem thickening_after_transport (hD : 2 ≤ D) (E F V : Set (Vec D))
    (hE : Bornology.IsBounded E) (he : IsOpen E) (he' : E.Nonempty)
    (hF : Bornology.IsBounded F) (hf : IsOpen F) (hf' : F.Nonempty)
    (hV : V.Finite) (hnz : 0 ∉ V) (A : ℝ) (hA : 1 ≤ A)
    (hseg : ∀ q ∈ F, ∃ v ∈ V, ∃ z : Vec D,
      (∀ t : ℝ, |t| ≤ 1 / 2 → z + t • v ∈ E) ∧
      ∃ t : ℝ, |t| < A / 2 ∧ q = z + t • v)
    (U : Vec D ≃ₗ[ℝ] Vec D) (δ γ : ℝ) (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1) :
    Realizes (U '' V) A δ ((1 - γ) * (volume.real F / volume.real E)) := by
  sorry

/-- Corollary 7.5. Finite configurations suffice for infinite rank. Arbitrary
measurable unions also obstruct both restricted weak bounds for countably many axes. -/
theorem kakeya_obstruction (hD : 2 ≤ D) (S : Set (Vec D)) (hS : 0 ∉ S)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) :
    (rankW η S = ⊤ → Kakeya S true) ∧
    (Kakeya S true → ∀ p : ℝ, 1 ≤ p → ∀ t, ¬ Restricted t S p) ∧
    (CountableAxes S → Kakeya S → ∀ p : ℝ, 1 ≤ p → ∀ t, ¬ Restricted t S p) := by
  sorry

/-- Coordinate pairs in increasing order. -/
abbrev PairIndex (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}

/-- A fixed smooth cutoff with the support and plateau specified in Section 8. -/
def Cutoff (m : ℕ) (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ HasCompactSupport θ ∧
    tsupport θ ⊆ Ioo (1 / (4 * m : ℝ)) (8 * m : ℝ) ∧
    ∀ x ∈ Icc (1 / (2 * m : ℝ)) (4 * m : ℝ), θ x = 1

/-- The dyadic multiplier for a single pair, set to zero at a zero denominator. -/
def kappa (θ : ℝ → ℝ) (σ : PairIndex m) (l : ℤ) (ξ : Vec m) : ℝ :=
  if ξ σ.val.2 = 0 then 0 else θ ((2 : ℝ) ^ (-l) * (-ξ σ.val.1 / ξ σ.val.2))

/-- Product of the selected symbols with independent dyadic indices for the pairs. -/
def symbol (θ : ℝ → ℝ) (Γ : Finset (PairIndex m)) (μ : ↥Γ → ℤ) (ξ : Vec m) : ℂ :=
  ∏ σ : ↥Γ, (kappa θ σ.val (μ σ) ξ : ℂ)

/-- Inverse Fourier integral of the product symbol times the Fourier transform
of a Schwartz input, in the two-pi convention. -/
def multiplierTest (θ : ℝ → ℝ) (Γ : Finset (PairIndex m)) (μ : ↥Γ → ℤ)
    (f : SchwartzMap (Vec m) ℂ) (x : Vec m) : ℂ :=
  ∫ ξ : Vec m, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * symbol θ Γ μ ξ *
    (∫ y : Vec m, Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) * f y)

/-- Complex Lebesgue space used for the multiplier extensions. -/
abbrev LpC (m : ℕ) (p : ℝ) := Lp ℂ (ENNReal.ofReal p) (volume : Measure (Vec m))

/-- Lemma 8.1. The extensions are constructed in the conclusion, with their
Schwartz actions prescribed by Fourier integrals. The bound is uniform in Γ and J. -/
theorem pair_square_function (m : ℕ) (hm : 2 ≤ m) :
    (∃ θ : ℝ → ℝ, Cutoff m θ) ∧
    ∀ θ : ℝ → ℝ, Cutoff m θ → ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
    ∀ Γ : Finset (PairIndex m), Γ.Nonempty →
      ∃ K : (↥Γ → ℤ) → (LpC m p →ₗ[ℂ] LpC m p),
        (∀ μ, ∀ f : SchwartzMap (Vec m) ℂ,
          (K μ (f.toLp (ENNReal.ofReal p) volume) : Vec m → ℂ) =ᵐ[volume]
            multiplierTest θ Γ μ f) ∧
        ∀ J : Finset (↥Γ → ℤ), ∀ f : LpC m p,
          eLpNorm (fun x => Real.sqrt (∑ μ ∈ J, ‖K μ f x‖ ^ 2)) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * eLpNorm (f : Vec m → ℂ) (ENNReal.ofReal p) volume := by
  sorry

/-- Lemma 8.2. Finite complexity gives a common line bound for the full operator
and its finite restrictions. -/
theorem line_of_complexity (D b : ℕ) (hD : 1 ≤ D) (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Vec D), 0 ∉ S → Complexity false b S →
      CountableAxes S ∧ ∀ U ⊆ S, (U = S ∨ U.Finite) → StrongAt .line U p C := by
  sorry

/-- Proposition 8.3. Requiring orthonormal coordinates costs only a function of D and b. -/
theorem orthogonal_complexity (D b : ℕ) :
    ∃ B : ℕ, ∀ S : Set (Vec D), 0 ∉ S → Complexity false b S → Complexity true B S := by
  sorry

/-- Lemma 8.4. Pointwise control for countably many axes with a dimensional constant. -/
theorem line_to_cylinder (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Vec D), 0 ∉ S → CountableAxes S →
      ∀ p : ℝ, 1 < p → ∀ f : Vec D → ℂ, MemLp f (ENNReal.ofReal p) volume →
        ∀ᵐ x ∂volume, tubeMax S (fun y => ‖f y‖ₑ) x ≤
          ENNReal.ofReal C * lineMax S (ballMax (fun y => ‖f y‖ₑ)) x := by
  sorry

/-- Proposition 9.1. Uniform scalar depth on a family of bounded sets and finite
complete-gap covers. The quantitative annular bound uses precisely the input order. -/
theorem scalar_characterization (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) :
    (∀ F : Set (Set ℝ), (∀ U ∈ F, Bornology.IsBounded U) →
      ((∃ N : ℕ, ∀ U ∈ F, scalarW η U ≤ (N : ℕ∞) + 1) ↔
        ∃ q K : ℕ, ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ U ∈ F, Pieces K U (Lac lam q))) ∧
    ∀ q : ℕ, ∃ K : ℕ, ∀ U : Set ℝ, scalarW η U ≤ (q : ℕ∞) + 1 → Ann K q U := by
  sorry

/-- Theorem 9.2. Fixed observations characterize the section tests and recover
the entire adaptive rank in dimension two. -/
theorem fixed_observations (hD : 2 ≤ D) (S : Set (Vec D)) (hS : UnitSet S)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) :
    (SectionCover S ↔ fixedW η S < ⊤) ∧ (D = 2 → fixedW η S = rankW η S) := by
  sorry

/-- Corollary 9.3. The very same explicit family works at every tolerance,
with the first coordinate as the common denominator in the infinite-rank witness. -/
theorem strict_separation (D : ℕ) (hD : 3 ≤ D) (o : OrderingOfWords) :
    let X : Form D := EuclideanSpace.projₗ (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hD⟩ : Fin D)
    ∀ η : ℝ, 0 < η → η < 1 / 2 →
      fixedW η (exampleSet D o) < ⊤ ∧ weight η (exampleSet D o) X = ⊤ ∧
        rankW η (exampleSet D o) = ⊤ := by
  sorry

/-- Corollary 9.4. The implications between amended sublacunarity, Kakeya-type
sets and unboundedness, including both failures and the planar converse. -/
theorem amended_implications (D : ℕ) (hD : 2 ≤ D) :
    (∀ S : Set (Vec D), UnitSet S →
      (¬ SectionCover S → Kakeya S) ∧ (Kakeya S ↔ BothUnbounded S) ∧
      (D = 2 → (¬ SectionCover S ↔ Kakeya S))) ∧
    (3 ≤ D → (∃ S : Set (Vec D), UnitSet S ∧ Kakeya S ∧ SectionCover S) ∧
      ∃ S : Set (Vec D), UnitSet S ∧ BothUnbounded S ∧ SectionCover S) := by
  sorry

/-- Proposition 10.1. Closure with an arbitrarily small increase in tolerance,
and closure invariance at each single exponent for each operator. -/
theorem closure_stability (hD : 2 ≤ D) (S : Set (Vec D)) (hS : 0 ∉ S)
    (η ε : ℝ) (hη : 0 < η) (hηε : η < ε) (he : ε < 1 / 2) :
    rankW η S ≤ rankW η (closure S) ∧ rankW η (closure S) ≤ rankW ε S ∧
    ∀ p : ℝ, 1 < p → ∀ t, Strong t S p ↔ Strong t (closure S) p := by
  sorry

/-- Transversality of the base segment vectors and the strip displacements.
In particular both vectors of each pair are nonzero. -/
def Transverse (b v : Fin n → Vec 2) : Prop :=
  ∀ j, ∀ s t : ℝ, s • b j + t • v j = 0 → s = 0 ∧ t = 0

/-- The full planar union for a = 0 and the terminal half union for a = 1/2. -/
def strips (z b v : Fin n → Vec 2) (a : ℝ) : Set (Vec 2) :=
  {x | ∃ j : Fin n, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc a 1, x = z j + s • b j + t • v j}

/-- Nonzero planar displacements realized by arbitrary signed multiples of the axes. -/
def projected (S : Set (Vec D)) (L : Vec D →ₗ[ℝ] Vec 2) :=
  (L '' parallelSet S) \ {0}

/-- Proposition B.1. Geometric lifting of a finite planar family with extension factor four. -/
theorem planar_lifting (hn : 1 ≤ n) (S : Set (Vec D)) (hS : UnitSet S)
    (L : Vec D →ₗ[ℝ] Vec 2) (hL : Function.Surjective L) (z b v : Fin n → Vec 2)
    (ht : Transverse b v) (hv : ∀ j, v j ∈ projected S L)
    (γ δ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) (hδ : 0 < δ) :
    Realizes S 4 δ ((1 - γ) * (volume.real (strips z b v 0) / volume.real (strips z b v (1 / 2)))) := by
  sorry

/-- Lemma B.2. Continuity of both finite-union areas and lifting from the closure
of the nonzero projected displacements, with arbitrary positive loss and radius cap. -/
theorem planar_continuity (hn : 1 ≤ n) (z b v : Fin n → Vec 2) (ht : Transverse b v) :
    ContinuousAt (fun w => volume.real (strips z b w 0)) v ∧
    ContinuousAt (fun w => volume.real (strips z b w (1 / 2))) v ∧
    ∀ D : ℕ, ∀ S : Set (Vec D), UnitSet S → ∀ L : Vec D →ₗ[ℝ] Vec 2, Function.Surjective L →
      (∀ j, v j ∈ closure (projected S L)) → ∀ γ δ : ℝ, 0 < γ → γ < 1 → 0 < δ →
      Realizes S 4 δ ((1 - γ) * (volume.real (strips z b v 0) / volume.real (strips z b v (1 / 2)))) := by
  sorry

end PalomarR112
end
