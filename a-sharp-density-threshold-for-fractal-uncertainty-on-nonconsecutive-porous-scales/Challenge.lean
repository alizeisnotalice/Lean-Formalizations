module

public import Mathlib

/-!
# A sharp density threshold for fractal uncertainty on nonconsecutive porous scales

Hexagon 2612.08029v1. Six numbered results and a simultaneous choice of constants.
The signals are complex L² functions on Euclidean space with Lebesgue measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory FourierTransform Metric

namespace PalomarR493

/-- Euclidean d-space. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Integer lattice in d dimensions. -/
abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- Complex square-integrable functions modulo equality almost everywhere. -/
abbrev Signal (d : ℕ) := Lp (α := Space d) ℂ 2 volume

/-- Schwartz functions for the examples and the localization argument. -/
abbrev Test (d : ℕ) := SchwartzMap (Space d) ℂ

variable {d : ℕ}

/-- Mathlib's Plancherel transform with phase −2πi x·ξ vanishes a.e. off S. -/
def BandLimited (f : Signal d) (S : Set (Space d)) : Prop :=
  ∀ᵐ ξ ∂(volume : Measure (Space d)), ξ ∉ S → (𝓕 f : Signal d) ξ = 0

/-- Local L² norm. -/
def localNorm (f : Signal d) (X : Set (Space d)) : ℝ :=
  Real.sqrt (∫ x in X, ‖f x‖ ^ 2)

/-- Ball porosity at diameter R, globally over all centers. -/
def BallPorous (X : Set (Space d)) (ν R : ℝ) : Prop :=
  ∀ x : Space d, ∃ y : Space d,
    ball y (ν * R) ⊆ ball x (R / 2) ∧ Disjoint (ball y (ν * R)) X

/-- Line porosity also prescribes an arbitrary diameter of the outer ball. -/
def LinePorous (Y : Set (Space d)) (ν R : ℝ) : Prop :=
  ∀ x e : Space d, ‖e‖ = 1 → ∃ s : ℝ, |s| ≤ R / 2 ∧
    ball (x + s • e) (ν * R) ⊆ ball x (R / 2) ∧ Disjoint (ball (x + s • e) (ν * R)) Y

/-- Physical length at integer index i. -/
def lengthAt (i : ℤ) : ℝ := (2 : ℝ) ^ (-i)

/-- Good scales from (1.1), using Lebesgue measurability. -/
def Good (ν : ℝ) (N : ℕ) (X Y : Set (Space d)) (A B : Finset ℕ) : Prop :=
  1 ≤ N ∧ NullMeasurableSet X volume ∧ NullMeasurableSet Y volume ∧
  A ⊆ Finset.range N ∧ B ⊆ Finset.range N ∧
  (∀ i ∈ A, BallPorous X ν (lengthAt (i + (1 : ℤ)))) ∧
  (∀ j ∈ B, LinePorous Y ν ((2 : ℝ) ^ j))

/-- Lower density requirements, without rounding real parameters. -/
def Densities (a b : ℝ) (N : ℕ) (A B : Finset ℕ) : Prop :=
  a * N ≤ (A.card : ℝ) ∧ b * N ≤ (B.card : ℝ)

/-- Closed box of coordinate radius R. -/
def box (d : ℕ) (R : ℝ) : Set (Space d) := {x | ∀ l, |x l| ≤ R}

/-- The supercritical estimate, with constants uniform for fixed excess η. -/
def Decay (d : ℕ) (ν : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C₀ β : ℝ, 0 < C₀ ∧ 0 < β ∧
    ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a + b - 1 = η →
    ∀ (N : ℕ) (X Y : Set (Space d)) (A B : Finset ℕ),
      Good ν N X Y A B → Densities a b N A B →
      ∀ f : Signal d, BandLimited f Y →
        localNorm f X ≤ C₀ * (lengthAt N) ^ β * ‖f‖

/-- Compact balls in the required boxes. The positive ratio is chosen before N. -/
def Sharpness (d : ℕ) (ν : ℝ) : Prop :=
  ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a + b ≤ 1 →
    ∃ ratio : ℝ, 0 < ratio ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ (x y : Space d) (s t : ℝ), 0 < s ∧ 0 < t ∧
      let X := closedBall x s
      let Y := closedBall y t
      IsCompact X ∧ IsCompact Y ∧ X ⊆ box d 1 ∧ Y ⊆ box d ((2 : ℝ) ^ N) ∧
      ∃ (A B : Finset ℕ) (f : Test d),
        Good ν N X Y A B ∧ Densities a b N A B ∧ f ≠ 0 ∧
        tsupport (𝓕 f : Test d) ⊆ Y ∧ 0 < ‖f.toLp 2 volume‖ ∧
        localNorm (f.toLp 2 volume) X / ‖f.toLp 2 volume‖ = ratio

/-- Theorem 1.1, including the converse on the equality line and at both endpoints. -/
theorem theorem_1_1 (d : ℕ) (hd : 1 ≤ d) (ν : ℝ) (hν : ν ∈ Set.Ioo 0 (1 / 4)) :
    Decay d ν ∧ Sharpness d ν := by
  sorry

/-- The cited estimate (2.1). This is included in the joint constants target.
The closed thickening of the empty set is empty. -/
def SingleScale (d : ℕ) (ν c C H δ : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧ 0 < H ∧ δ ∈ Set.Ioo 0 (1 / 16) ∧
  ∀ (S : Set (Space d)) (R ρ : ℝ), 4 / ν ≤ R → H ≤ ρ * R → LinePorous S ν R →
    ∀ g : Signal d, BandLimited g (cthickening 1 S) → ∀ y : Space d,
      localNorm g (ball y ((1 + δ / 2) * ρ)) ≤
        Real.exp (C * ρ * R) * localNorm g (ball y ρ) + Real.exp (-c * ρ * R) * ‖g‖

/-- Center of a unit cell. -/
def latticePoint (k : Lattice d) : Space d := WithLp.toLp 2 (fun l => (k l : ℝ))

/-- Half-open cells with no omitted or duplicated faces. -/
def cell (k : Lattice d) : Set (Space d) :=
  {x | ∀ l, x l - (k l : ℝ) ∈ Set.Ico (-(1 / 2)) (1 / 2)}

/-- The radii r_ℓ including r₀. -/
def radius (d : ℕ) (δ : ℝ) (ℓ : ℕ) : ℝ :=
  (1 + Real.sqrt d) / (1 + δ / 2) ^ ℓ

/-- Only the entries numbered 1 through J are used. -/
def Separated (J m : ℕ) (u : ℕ → ℤ) : Prop :=
  (m : ℤ) ≤ u 1 ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < J → (m : ℤ) ≤ u (ℓ + 1) - u ℓ

/-- Line porosity at all the specified offsets. -/
def PorousAt (S : Set (Space d)) (ν : ℝ) (J : ℕ) (u : ℕ → ℤ) : Prop :=
  ∀ ℓ ∈ Finset.Icc 1 J, LinePorous S ν ((2 : ℝ) ^ (u ℓ))

/-- The actual chain cost E. -/
def cost (d : ℕ) (δ : ℝ) (J : ℕ) (u : ℕ → ℤ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 J, radius d δ ℓ * (2 : ℝ) ^ (u ℓ)

/-- Lemma 2.1 as a family. J depends on r and m depends on r, ε.
Both are chosen before the offsets, the set, the cell and the function. -/
def Chain (d : ℕ) (ν C δ : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ) : Prop :=
  0 < C ∧ δ ∈ Set.Ioo 0 (1 / 16) ∧
  ∀ r : ℝ, r ∈ Set.Ioo 0 (1 / 2) →
    IsLeast {ℓ : ℕ | 1 ≤ ℓ ∧ radius d δ ℓ ≤ r} (J r) ∧
    ∀ ε : ℝ, ε ∈ Set.Ioo 0 1 → 1 ≤ m r ε ∧
      ∀ u : ℕ → ℤ, Separated (J r) (m r ε) u →
      ∀ S : Set (Space d), PorousAt S ν (J r) u →
      ∀ (k : Lattice d) (x : Space d), ball x r ⊆ cell k →
      ∀ g : Signal d, BandLimited g (cthickening 1 S) →
        localNorm g (cell k) ≤ Real.exp (C * cost d δ (J r) u) *
          localNorm g (ball x r) + ε * ‖g‖

/-- Lemma 2.1. -/
theorem lemma_2_1 (d : ℕ) (hd : 1 ≤ d) (ν : ℝ) (hν : ν ∈ Set.Ioo 0 (1 / 4)) :
    ∃ (C δ : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ), Chain d ν C δ J m := by
  sorry

/-- Union over an arbitrary subset of the integer lattice. -/
def cells (G : Set (Lattice d)) : Set (Space d) := ⋃ k ∈ G, cell k

/-- Union of the chosen open balls. Values of x outside G play no role. -/
def holes (G : Set (Lattice d)) (x : Lattice d → Space d) (r : ℝ) : Set (Space d) :=
  ⋃ k ∈ G, ball (x k) r

/-- Local weighted mass at scale t. Section 3 uses t = 1. -/
def mass (F : Set (Space d)) (t : ℝ) (f : Signal d) (D : Set (Space d)) : ℝ :=
  ∫ x in D, ‖f x‖ ^ 2 / (1 + infDist x F / t)

/-- Schwartz cutoff fixed in Section 3. -/
def Cutoff (φ : Test d) : Prop :=
  IsCompact (tsupport (𝓕 φ : Test d)) ∧ tsupport (𝓕 φ : Test d) ⊆ ball 0 (1 / 2) ∧
  ∀ x ∈ cell (0 : Lattice d), 1 ≤ ‖φ x‖

/-- Both weighted inequalities and their all-cell specialization in Lemma 3.1. -/
def Weighted (d : ℕ) (ν C δ P : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ) : Prop :=
  ∀ r : ℝ, r ∈ Set.Ioo 0 (1 / 2) → ∀ ε : ℝ, ε ∈ Set.Ioo 0 1 →
  ∀ v : ℕ → ℤ, Separated (J r) (m r ε) v →
  ∀ S : Set (Space d), PorousAt S ν (J r) v →
  ∀ F : Set (Space d), F.Nonempty →
  ∀ (G : Set (Lattice d)) (x : Lattice d → Space d), (∀ k ∈ G, ball (x k) r ⊆ cell k) →
  ∀ u : Signal d, BandLimited u S →
    let E := cost d δ (J r) v
    let D := mass F 1 u (cells G)
    let U := mass F 1 u (holes G x r)
    let M := mass F 1 u Set.univ
    Real.sqrt D ≤ P * Real.exp (C * E) * Real.sqrt U + P * ε * Real.sqrt M ∧
    (P ^ 2)⁻¹ * Real.exp (-2 * C * E) * (max (Real.sqrt D - P * ε * Real.sqrt M) 0) ^ 2 ≤ U ∧
    (G = Set.univ → ε = 1 / (2 * P) → (4 * P ^ 2)⁻¹ * Real.exp (-2 * C * E) * M ≤ U)

/-- The order of choices for Section 3 and later. P(φ) = C_φ is fixed before ν.
A single set of chain parameters works for every admissible cutoff. -/
def Uniform (d : ℕ) (claim : ℝ → ℝ → ℝ → ℝ → (ℝ → ℕ) → (ℝ → ℝ → ℕ) → Prop) : Prop :=
  ∃ P : Test d → ℝ, (∀ φ : Test d, Cutoff φ → 1 ≤ P φ) ∧
    ∀ ν : ℝ, ν ∈ Set.Ioo 0 (1 / 4) →
    ∃ (C δ : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ),
      Chain d ν C δ J m ∧ ∀ φ : Test d, Cutoff φ → claim ν C δ (P φ) J m

/-- Lemma 3.1. -/
theorem lemma_3_1 (d : ℕ) (hd : 1 ≤ d) : Uniform d (Weighted d) := by
  sorry

/-- Frequency offsets j_ℓ − i use signed subtraction. -/
def offsets (i : ℤ) (j : ℕ → ℕ) (ℓ : ℕ) : ℤ := (j ℓ : ℤ) - i

/-- A chain of actual B-indices satisfying (4.1). -/
def Matches (B : Finset ℕ) (i : ℤ) (J m : ℕ) (j : ℕ → ℕ) : Prop :=
  Separated J m (offsets i j) ∧ ∀ ℓ ∈ Finset.Icc 1 J, j ℓ ∈ B

/-- The first eligible B-index at every step, including the first. -/
def Greedy (B : Finset ℕ) (i : ℕ) (J m : ℕ) (j : ℕ → ℕ) : Prop :=
  IsLeast {n | n ∈ B ∧ i + m ≤ n} (j 1) ∧
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < J → IsLeast {n | n ∈ B ∧ j ℓ + m ≤ n} (j (ℓ + 1))

/-- All feasible physical indices. -/
def matched (A B : Finset ℕ) (J m : ℕ) : Finset ℕ := by
  classical
  exact A.filter fun i => ∃ j, Matches B i J m j

/-- The factor κ₀, with P = C_φ. -/
def kappa (r P : ℝ) : ℝ := r / ((1 + 2 * r) * 4 * P ^ 2)

/-- Proposition 4.1. The greedy chains can reuse indices across different i.
The product and its exponential majorant apply to the same input. -/
def Survival (d : ℕ) (ν C δ P : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ) : Prop :=
  let r := ν / 4
  let M := m r (1 / (2 * P))
  let κ := kappa r P
  ∀ (N : ℕ) (X Y : Set (Space d)) (A B : Finset ℕ), Good ν N X Y A B →
    let I := matched A B (J r) M
    ∃ j : ℕ → ℕ → ℕ, (∀ i ∈ I, Greedy B i (J r) M (j i)) ∧
      ∀ f : Signal d, BandLimited f Y →
        let loss := fun i : ℕ => Real.exp (-2 * C * cost d δ (J r) (offsets i (j i)))
        let product := (∏ i ∈ I, Real.sqrt (1 - κ * loss i)) * ‖f‖
        localNorm f X ≤ product ∧ product ≤ Real.exp (-(κ / 2) * ∑ i ∈ I, loss i) * ‖f‖

/-- Proposition 4.1 with the choices made in Lemmas 2.1 and 3.1. -/
theorem proposition_4_1 (d : ℕ) (hd : 1 ≤ d) :
    Uniform d (fun ν C δ P J m => Weighted d ν C δ P J m ∧ Survival d ν C δ P J m) := by
  sorry

/-- Physical holes inside the specified balls, only for the selected cells. -/
def HasHoles (X : Set (Space d)) (ν t : ℝ) (G : Set (Lattice d)) : Prop :=
  ∀ k ∈ G, ∃ y : Space d,
    ball y (ν * t / 2) ⊆ ball (t • latticePoint k) (t / 4) ∧ Disjoint (ball y (ν * t / 2)) X

/-- Proposition 4.2. Here i need not be in A. The matching chain need not be greedy. -/
def Partial (d : ℕ) (ν C δ P : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ) : Prop :=
  let r := ν / 4
  ∀ ε : ℝ, ε ∈ Set.Ioo 0 1 →
  ∀ (N : ℕ) (X Y : Set (Space d)) (A B : Finset ℕ), Good ν N X Y A B → X.Nonempty →
  ∀ f : Signal d, f ≠ 0 → BandLimited f Y →
  ∀ (i : ℤ) (G : Set (Lattice d)), HasHoles X ν (lengthAt i) G →
  ∀ j : ℕ → ℕ, Matches B i (J r) (m r ε) j →
    let t := lengthAt i
    let M := fun s : ℝ => mass X s f Set.univ
    let θ := mass X t f ((fun x => t • x) '' (cells G)) / M t
    let E := cost d δ (J r) (offsets i j)
    let factor := (max (Real.sqrt θ - P * ε) 0) ^ 2
    M (t / 2) ≤ (1 - r / (1 + 2 * r) * (P ^ 2)⁻¹ * Real.exp (-2 * C * E) * factor) * M t ∧
    (∀ θ₀ : ℝ, θ₀ ≤ θ → 0 < θ₀ → ε ≤ Real.sqrt θ₀ / (2 * P) → θ₀ / 4 ≤ factor)

/-- Proposition 4.2, including the uniform positive-part lower bound. -/
theorem proposition_4_2 (d : ℕ) (hd : 1 ≤ d) :
    Uniform d (fun ν C δ P J m => Weighted d ν C δ P J m ∧ Partial d ν C δ P J m) := by
  sorry

/-- H_L uses only the actual B-indices in (i, i+L]. -/
def windowCount (A B : Finset ℕ) (K L : ℕ) : ℕ :=
  (A.filter fun i => K ≤ (B ∩ Finset.Ioc i (i + L)).card).card

/-- Lemma 5.1. K can be any positive product Jm. The bound uses signed subtraction. -/
theorem lemma_5_1 (N J m L : ℕ) (hN : 1 ≤ N) (hJ : 1 ≤ J) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (A B : Finset ℕ) (hA : A ⊆ Finset.range N) (hB : B ⊆ Finset.range N) :
    (A.card : ℤ) + B.card - N - ((J * m : ℕ) : ℤ) * ⌈(N : ℝ) / L⌉ ≤
      (windowCount A B (J * m) L : ℤ) := by
  sorry

/-- Joint existence for Sections 2–4. The single-scale estimate is a conclusion.
No external analytic estimate or admissible cutoff is assumed to be available. -/
theorem jointConstants (d : ℕ) (hd : 1 ≤ d) :
    (∃ φ : Test d, Cutoff φ) ∧
    ∃ P : Test d → ℝ, (∀ φ : Test d, Cutoff φ → 1 ≤ P φ) ∧
      ∀ ν : ℝ, ν ∈ Set.Ioo 0 (1 / 4) →
      ∃ (c C H δ : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ),
        SingleScale d ν c C H δ ∧ Chain d ν C δ J m ∧
        ∀ φ : Test d, Cutoff φ →
          Weighted d ν C δ (P φ) J m ∧ Survival d ν C δ (P φ) J m ∧ Partial d ν C δ (P φ) J m := by
  sorry

end PalomarR493
