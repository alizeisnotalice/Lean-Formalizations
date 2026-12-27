module

public import Mathlib

/-! # Additive Energy on Varieties Without Real Lines

Comparison targets for Hexagon 2612.07284v3. Algebraic sets, components, dimension
and degree are described directly in affine coordinates over the complex numbers. -/

@[expose] public section

noncomputable section

open scoped Classical

namespace PalomarR163

/-- Real affine coordinates. -/
abbrev RealPoints (n : ℕ) := Fin n → ℝ

/-- Complex affine coordinates. -/
abbrev Points (n : ℕ) := Fin n → ℂ

variable {n k : ℕ}

/-- Coordinatewise inclusion of the real points into complex affine space. -/
def embed (x : RealPoints n) : Points n := fun i => (x i : ℂ)

/-- A Zariski closed set is a common zero set of complex polynomials. -/
def algebraic (V : Set (Points n)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) ℂ),
    ∀ x, x ∈ V ↔ ∀ f ∈ S, MvPolynomial.eval x f = 0

/-- Nonempty algebraic set irreducible for the Zariski topology. -/
def irreducible (V : Set (Points n)) : Prop :=
  algebraic V ∧ V.Nonempty ∧ ∀ U W : Set (Points n),
    algebraic U → algebraic W → V ⊆ U ∪ W → V ⊆ U ∨ V ⊆ W

/-- A maximal irreducible algebraic subset of V. -/
def component (V U : Set (Points n)) : Prop :=
  irreducible U ∧ U ⊆ V ∧
    ∀ W : Set (Points n), irreducible W → U ⊆ W → W ⊆ V → W = U

/-- Existence of a chain of irreducible closed subsets with d strict inclusions. -/
def chain (V : Set (Points n)) (d : ℕ) : Prop :=
  ∃ c : Fin (d + 1) → Set (Points n), StrictMono c ∧ ∀ i, irreducible (c i) ∧ c i ⊆ V

/-- Complex dimension at most d, also valid for the empty set. -/
def dimAtMost (V : Set (Points n)) (d : ℕ) : Prop := ¬ chain V (d + 1)

/-- Complex dimension exactly d. -/
def dimExactly (V : Set (Points n)) (d : ℕ) : Prop := chain V d ∧ dimAtMost V d

/-- The possible sizes of finite complementary affine linear sections of U. -/
def sectionSizes (U : Set (Points n)) (d : ℕ) : Set ℕ :=
  {m | ∃ (L : Points n →ₗ[ℂ] Points d) (b : Points d),
    Function.Surjective L ∧ {z ∈ U | L z = b}.Finite ∧ {z ∈ U | L z = b}.ncard = m}

/-- Geometric degree of an irreducible component via the largest finite section. -/
def componentDegree (U : Set (Points n)) (e : ℕ) : Prop :=
  ∃ d : ℕ, dimExactly U d ∧ IsGreatest (sectionSizes U d) e

/-- Total degree bound, with a contribution from every maximal irreducible component. -/
def degreeAtMost (V : Set (Points n)) (B : ℝ) : Prop :=
  ∃ (s : Finset (Set (Points n))) (e : Set (Points n) → ℕ),
    (∀ U, U ∈ s ↔ component V U) ∧
    (∀ U ∈ s, componentDegree U (e U)) ∧ (∑ U ∈ s, (e U : ℝ)) ≤ B

/-- The real locus of V. -/
def realLocus (V : Set (Points n)) : Set (RealPoints n) := {x | embed x ∈ V}

/-- Exclusion of all real affine lines with nonzero direction. -/
def noLine (V : Set (Points n)) : Prop :=
  ¬ ∃ x v : RealPoints n, v ≠ 0 ∧ ∀ s : ℝ, x + s • v ∈ realLocus V

/-- The number of ordered additive quadruples, viewed as a real number. -/
def energy (A : Finset (RealPoints n)) : ℝ :=
  ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun z => z.1.1 + z.1.2 = z.2.1 + z.2.2)).card : ℝ)

/-- Dimension exponent aₖ including k = 0,1. -/
def exponent (k : ℕ) : ℝ := if k ≤ 1 then 2 else 3 - 2 / (k : ℝ)

/-- The geometric and cardinality hypotheses of Theorem 1.1. -/
def instanceOfProblem (k : ℕ) (B : ℝ) (V : Set (Points n))
    (A : Finset (RealPoints n)) : Prop :=
  algebraic V ∧ dimAtMost V k ∧ degreeAtMost V B ∧ noLine V ∧
    (∀ x ∈ A, x ∈ realLocus V) ∧ 1 ≤ A.card

/-- Theorem 1.1. Polynomial dependence on degree with a power loss, and logarithmic
loss at fixed degree for dimensions at least three. -/
theorem theorem_1_1 (n k : ℕ) :
    (∀ ε : ℝ, 0 < ε → ∃ C L : ℝ, 0 < C ∧ 0 ≤ L ∧
      ∀ (B : ℝ) (V : Set (Points n)) (A : Finset (RealPoints n)),
        instanceOfProblem k B V A →
        energy A ≤ C * B ^ L * (A.card : ℝ) ^ (exponent k + ε)) ∧
    (3 ≤ k → ∀ B : ℝ, ∃ C L : ℝ, 0 < C ∧ 0 ≤ L ∧
      ∀ (V : Set (Points n)) (A : Finset (RealPoints n)),
        instanceOfProblem k B V A →
        energy A ≤ C * (A.card : ℝ) ^ (exponent k) *
          (Real.log (2 + (A.card : ℝ))) ^ L) := by
  sorry

/-- The translated intersection V ∩ (V + t) over the complex numbers. -/
def translatedIntersection (V : Set (Points n)) (t : RealPoints n) : Set (Points n) :=
  {z ∈ V | z - embed t ∈ V}

/-- Lemma 2.1. Every nonzero real translation cuts the dimension by at least one. -/
theorem lemma_2_1 (V : Set (Points n)) (B : ℝ) (hk : 0 < k)
    (hirr : irreducible V) (hdim : dimExactly V k) (hdeg : degreeAtMost V B)
    (hreal : (realLocus V).Nonempty) (hline : noLine V) (t : RealPoints n) (ht : t ≠ 0) :
    dimAtMost (translatedIntersection V t) (k - 1) ∧
      degreeAtMost (translatedIntersection V t) (B ^ 2) := by
  sorry

/-- Lemma 3.1. Fourth-root subadditivity without a disjointness hypothesis. -/
theorem lemma_3_1 (X Y : Finset (RealPoints n)) :
    energy (X ∪ Y) ^ ((1 : ℝ) / 4) ≤
      energy X ^ ((1 : ℝ) / 4) + energy Y ^ ((1 : ℝ) / 4) := by
  sorry

/-- The projection used in Sections 2 and 3, given by real linear forms on complex points. -/
def goodProjection (V : Set (Points n)) (B : ℝ) (π : RealPoints n →ₗ[ℝ] RealPoints k) :
    Prop :=
  ∃ L : Points n →ₗ[ℂ] Points k, (∀ x, L (embed x) = embed (π x)) ∧
    (∀ z : Points k, ∃ x ∈ V, L x = z) ∧
    ∀ z : Points k, {x ∈ V | L x = z}.Finite ∧ ({x ∈ V | L x = z}.ncard : ℝ) ≤ B

/-- Complement of the partition wall in the target of the projection. -/
def offWall (q : MvPolynomial (Fin k) ℝ) : Set (RealPoints k) :=
  {x | MvPolynomial.eval x q ≠ 0}

/-- Projected polynomial partition with the cell occupancy bound of Section 3. -/
def partition (Z : Finset (RealPoints k)) (q : MvPolynomial (Fin k) ℝ)
    (D : ℕ) (Cpart : ℝ) : Prop :=
  q ≠ 0 ∧ q.totalDegree ≤ D ∧ ∀ x ∈ offWall q,
    ((Z.filter (fun z => z ∈ connectedComponentIn (offWall q) x)).card : ℝ) ≤
      Cpart * Z.card / (D : ℝ) ^ k

/-- The cellular part Y of A. -/
def cellular (A : Finset (RealPoints n)) (π : RealPoints n →ₗ[ℝ] RealPoints k)
    (q : MvPolynomial (Fin k) ℝ) : Finset (RealPoints n) :=
  A.filter (fun x => π x ∈ offWall q)

/-- Occupied connected components, each counted just once. -/
def labels (A : Finset (RealPoints n)) (π : RealPoints n →ₗ[ℝ] RealPoints k)
    (q : MvPolynomial (Fin k) ℝ) : Finset (Set (RealPoints k)) :=
  (cellular A π q).image (fun x => connectedComponentIn (offWall q) (π x))

/-- The points of A above a single component of the complement of the wall. -/
def cell (A : Finset (RealPoints n)) (π : RealPoints n →ₗ[ℝ] RealPoints k)
    (U : Set (RealPoints k)) : Finset (RealPoints n) :=
  A.filter (fun x => π x ∈ U)

/-- Section 3 and Proposition 3.2. Polynomial partitioning of the projected set
and the crossing estimate for each such partition, with constants depending only on n. -/
theorem proposition_3_2 (n : ℕ) :
    ∃ Cpart C : ℝ, 0 < Cpart ∧ 0 < C ∧
    ∀ (k : ℕ) (B : ℝ) (D : ℕ) (V : Set (Points n))
      (A : Finset (RealPoints n)) (π : RealPoints n →ₗ[ℝ] RealPoints k),
      0 < k → 1 ≤ B → 4 * B ≤ D → irreducible V → dimExactly V k →
      degreeAtMost V B → noLine V → (realLocus V).Nonempty →
      (∀ x ∈ A, x ∈ realLocus V) → goodProjection V B π →
      (∃ q : MvPolynomial (Fin k) ℝ, partition (A.image π) q D Cpart) ∧
      ∀ q : MvPolynomial (Fin k) ℝ, partition (A.image π) q D Cpart →
        let K := C * B ^ n * (D : ℝ) ^ (k - 1)
        energy (cellular A π q) ≤ (1 + K) * (A.card : ℝ) ^ 2 +
          K ^ 2 * ∑ U ∈ labels A π q, energy (cell A π U) := by
  sorry

end PalomarR163
