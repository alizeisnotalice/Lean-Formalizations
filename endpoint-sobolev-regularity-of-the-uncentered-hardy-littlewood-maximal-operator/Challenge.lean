module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal NNReal Classical

namespace PTZ.R132

/-- Euclidean d-space with Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Vector measures representing distributional gradients. -/
abbrev Derivative (d : ℕ) := VectorMeasure (Space d) (Space d)

/-- Real signed measures in the directional decompositions. -/
abbrev Signed (d : ℕ) := VectorMeasure (Space d) ℝ

variable {d : ℕ}

/-- The critical Sobolev exponent d/(d-1). -/
def qd (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 1))

/-- Smooth, compactly supported scalar tests. -/
def Test (φ : Space d → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- A locally integrable function and a globally integrable weak gradient. -/
def HasGradientL1 (f : Space d → ℝ) (H : Space d → Space d) : Prop :=
  LocallyIntegrable f volume ∧ Integrable H volume ∧
    ∀ φ : Space d → ℝ, Test φ →
      (∫ x, φ x • H x) = -(∫ x, f x • gradient φ x)

/-- Global W^{1,1} membership with a specified weak gradient. -/
def Sobolev (f : Space d → ℝ) (H : Space d → Space d) : Prop :=
  Integrable f volume ∧ HasGradientL1 f H

/-- A distributional gradient of finite total variation, for locally integrable outputs. -/
def HasDerivative (f : Space d → ℝ) (D : Derivative d) : Prop :=
  LocallyIntegrable f volume ∧ D.variation univ < ⊤ ∧
    ∀ φ : Space d → ℝ, Test φ →
      (∫ᵛ x, φ x ∂•D) = -(∫ x, f x • gradient φ x)

/-- A global BV input with its vector derivative. -/
def BV (f : Space d → ℝ) (D : Derivative d) : Prop :=
  Integrable f volume ∧ HasDerivative f D

/-- The nontangential ball maximal function, including boundary centers. -/
def maximal (α : ℝ) (f : Space d → ℝ) (x : Space d) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : Space d) (_ : ‖c - x‖ ≤ α * r),
    ENNReal.ofReal (⨍ y in ball c r, |f y|)

/-- A real-valued representative at points where the maximal function is finite. -/
def M (α : ℝ) (f : Space d → ℝ) (x : Space d) : ℝ := (maximal α f x).toReal

/-- Finiteness and local Sobolev regularity of the maximal output with L¹ gradient. -/
def MaxGradient (α : ℝ) (f : Space d → ℝ) (H : Space d → Space d) : Prop :=
  (∀ᵐ x ∂volume, maximal α f x < ⊤) ∧ HasGradientL1 (M α f) H

/-- Theorem 1.1. The same constant on a compact aperture interval controls both the
weak gradient on W^{1,1} and total variation on BV. The output need only be locally integrable. -/
theorem theorem_1_1 (hd : 2 ≤ d) (a A : ℝ) (ha : 0 < a) (hA : a ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ Icc a A,
      (∀ (f : Space d → ℝ) (H : Space d → Space d), Sobolev f H →
        ∃ K, MaxGradient α f K ∧ eLpNorm K 1 volume ≤ ENNReal.ofReal C * eLpNorm H 1 volume) ∧
      (∀ (f : Space d → ℝ) (D : Derivative d), BV f D →
        (∀ᵐ x ∂volume, maximal α f x < ⊤) ∧
        ∃ E, HasDerivative (M α f) E ∧ E.variation univ ≤ ENNReal.ofReal C * D.variation univ) := by
  sorry

/-- Theorem 1.2. Simultaneous continuity in the positive aperture and the W^{1,1} input,
in the critical Lᵖ norm of values and the L¹ norm of gradients. -/
theorem theorem_1_2 (hd : 2 ≤ d) (f : Space d → ℝ) (F : ℕ → Space d → ℝ)
    (H : Space d → Space d) (G : ℕ → Space d → Space d)
    (α : ℝ) (a : ℕ → ℝ) (hf : Sobolev f H) (hF : ∀ j, Sobolev (F j) (G j))
    (hc : Tendsto (fun j => eLpNorm (F j - f) 1 volume + eLpNorm (G j - H) 1 volume)
      atTop (𝓝 0))
    (hα : 0 < α) (ha : ∀ j, 0 < a j) (ha' : Tendsto a atTop (𝓝 α)) :
    ∃ (K : Space d → Space d) (L : ℕ → Space d → Space d),
      MaxGradient α f K ∧ (∀ j, MaxGradient (a j) (F j) (L j)) ∧
      Tendsto (fun j => eLpNorm (M (a j) (F j) - M α f) (qd d) volume +
        eLpNorm (L j - K) 1 volume) atTop (𝓝 0) := by
  sorry

/-- A center body and a scalar averaging density, specified independently. -/
abbrev Pair (d : ℕ) := Set (Space d) × (Space d → ℝ)

/-- The angular tolerance a_d = 1/(16d). -/
def allowance (d : ℕ) : ℝ := 1 / (16 * (d : ℝ))

/-- The normal cutoff η_d, also called γ in Lemma 3.1. -/
def eta (d : ℕ) : ℝ := allowance d / (16 * Real.sqrt d)

/-- A supporting unit normal pointing into L at b. -/
def Inward (L : Set (Space d)) (b n : Space d) : Prop :=
  ‖n‖ = 1 ∧ ∀ y ∈ L, 0 ≤ inner ℝ n (y - b)

/-- The geometric assumptions on one center body, including the uniform segment condition (2.1). -/
def Body (ρ δ : ℝ) (L : Set (Space d)) : Prop :=
  IsClosed L ∧ Convex ℝ L ∧ L ⊆ closedBall 0 1 ∧ (∃ z, ball z ρ ⊆ L) ∧
    ∀ b ∈ frontier L, (∃! n, Inward L b n) ∧
      ∀ n, Inward L b n → ∀ w : Space d, ‖w‖ = 1 → inner ℝ n w ≤ -eta d →
        ∀ t ∈ Icc 0 δ, b - t • w ∈ L

/-- A probability density bounded by B and supported on the closed unit ball. -/
def Density (B : ℝ) (κ : Space d → ℝ) : Prop :=
  Integrable κ volume ∧ (∫ u, κ u) = 1 ∧
    ∀ᵐ u ∂volume, 0 ≤ κ u ∧ κ u ≤ B ∧ (u ∉ closedBall (0 : Space d) 1 → κ u = 0)

/-- A nonempty family with common structural parameters. -/
def Family (B ρ δ : ℝ) (F : Set (Pair d)) : Prop :=
  F.Nonempty ∧ ∀ P ∈ F, Body ρ δ P.1 ∧ Density B P.2

/-- The signed average with center x − rb. -/
def sample (g : Space d → ℝ) (P : Pair d) (x b : Space d) (r : ℝ) : ℝ :=
  ∫ u, g (x + r • (u - b)) * P.2 u

/-- Extended signed supremum in (2.2), over the whole radius set and the entire family. -/
def signedSup (F : Set (Pair d)) (I : Set ℝ) (g : Space d → ℝ) (x : Space d) : EReal :=
  ⨆ (r ∈ I) (P ∈ F) (b ∈ P.1), (sample g P x b r : EReal)

/-- The real representative of the signed supremum. -/
def S (F : Set (Pair d)) (I : Set ℝ) (g : Space d → ℝ) (x : Space d) : ℝ :=
  (signedSup F I g x).toReal

/-- An axis-parallel open cube of side length s centered at z. -/
def cube (z : Space d) (s : ℝ) : Set (Space d) := {x | ∀ i : Fin d, |x i - z i| < s / 2}

/-- Comparison of the singular variations, tested on every Borel Lebesgue-null set. -/
def SingularBound (C : ℝ) (E D : Derivative d) : Prop :=
  ∀ Z : Set (Space d), MeasurableSet Z → volume Z = 0 →
    E.variation Z ≤ ENNReal.ofReal C * D.variation Z

/-- Theorem 2.1. Global critical norm, variation, singular measure and local cube
estimates, uniform over the family, positive radius interval and BV datum. -/
theorem theorem_2_1 (hd : 2 ≤ d) (B ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Set (Pair d)) (I : Set ℝ) (g : Space d → ℝ) (D : Derivative d),
      Family B ρ δ F → I.Nonempty → Convex ℝ I → I ⊆ Ioi 0 → BV g D →
      (∀ᵐ x ∂volume, ⊥ < signedSup F I g x ∧ signedSup F I g x < ⊤) ∧
      eLpNorm (S F I g) (qd d) volume ≤ ENNReal.ofReal C * eLpNorm g (qd d) volume ∧
      ∃ E, HasDerivative (S F I g) E ∧ E.variation univ ≤ ENNReal.ofReal C * D.variation univ ∧
        SingularBound C E D ∧ ∀ (z : Space d) (s : ℝ), 0 < s → (∀ r ∈ I, r ≤ s / 4) →
          E.variation (cube z s) ≤ ENNReal.ofReal C * D.variation (cube z (3 * s)) := by
  sorry

/-- An orthonormal basis of the orthogonal complement of the unit vector n. -/
def Frame (n : Space d) (u : Fin (d - 1) → Space d) : Prop :=
  ‖n‖ = 1 ∧ (∀ i, inner ℝ n (u i) = 0) ∧
    ∀ i j, inner ℝ (u i) (u j) = if i = j then 1 else 0

/-- The directions n and n ± u_i of the one-sided test. -/
def directions (n : Space d) (u : Fin (d - 1) → Space d) : Finset (Space d) :=
  insert n ((Finset.univ.image (fun i => n + u i)) ∪ (Finset.univ.image (fun i => n - u i)))

/-- A finite signed measure at relative size h. Below unit size it has zero mass
and support diameter at most 2 sqrt(d) s h. -/
def Piece (s h : ℝ) (β : Signed d) : Prop :=
  β.variation univ < ⊤ ∧ 0 < h ∧ h ≤ 1 ∧
    (h < 1 → β univ = 0 ∧ ∃ K : Set (Space d), IsClosed K ∧ β.variation Kᶜ = 0 ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 2 * Real.sqrt d * s * h)

/-- The residual after subtracting the finite list of signed errors is nonnegative
on Ω, expressed on all measurable subsets. -/
def Decomposes (g : Space d → ℝ) (v : Space d) (Ω : Set (Space d))
    (s : ℝ) (L : List (ℝ × Signed d)) : Prop :=
  (∀ e ∈ L, Piece s e.1 e.2) ∧
  ∀ A : Set (Space d), MeasurableSet A → A ⊆ Ω →
    (L.map (fun e => e.2 A)).sum ≤ ∫ x in A, inner ℝ v (gradient g x)

/-- The sum D_n of the square-root-weighted total variations. -/
def errorSum (V : Finset (Space d)) (L : Space d → List (ℝ × Signed d)) : ℝ :=
  ∑ v ∈ V, ((L v).map (fun e => Real.sqrt e.1 * e.2.variation.real univ)).sum

/-- Lemma 3.1. The one-sided derivative estimate on one cube, with the factor B
outside the constant and an arbitrary nonempty compact set of radii in [s,2s]. -/
theorem lemma_3_1 (hd : 2 ≤ d) (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B s : ℝ) (F : Set (Pair d)) (J : Set ℝ) (g : Space d → ℝ)
      (z n : Space d) (u : Fin (d - 1) → Space d) (L : Space d → List (ℝ × Signed d)),
      Family B ρ δ F → F.Finite → 0 < s → J.Nonempty → IsCompact J → J ⊆ Icc s (2 * s) →
      Test g → Frame n u →
      (∀ v ∈ directions n u, Decomposes g v (cube z (21 * s)) s (L v)) →
      let G := S F J g
      (∫ x in cube z s ∩ {x | inner ℝ n (gradient G x) ≤ eta d * ‖gradient G x‖},
        ‖gradient G x‖) ≤ C * B * errorSum (directions n u) L := by
  sorry

/-- Integer labels of grid points. The level is a separate index. -/
abbrev Grid (d : ℕ) := Fin d → ℤ

/-- The dyadic scale s_k = 2⁻ᵏ. -/
def scale (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹

/-- The spatial point with label q in the grid at level k. -/
def node (k : ℕ) (q : Grid d) : Space d := WithLp.toLp 2 fun i => scale k * (q i : ℝ)

/-- The tensor product hat based at a grid point. -/
def hat (k : ℕ) (q : Grid d) (x : Space d) : ℝ :=
  ∏ i : Fin d, max (1 - |x i - node k q i| / scale k) 0

/-- The vector moment m_q of the hat against μ. -/
def moment (μ : Derivative d) (k : ℕ) (q : Grid d) : Space d :=
  ∫ᵛ x, hat k q x ∂•μ

/-- The hat mass a_q. -/
def mass (μ : Derivative d) (k : ℕ) (q : Grid d) : ℝ := ‖moment μ k q‖

/-- The closed neighborhood Y_q where marginal probabilities and costs are tested. -/
def neighborhood (k : ℕ) (q : Grid d) : Set (Space d) :=
  {x | ∀ i : Fin d, |x i - node k q i| ≤ 24 * scale k}

/-- A finite τ/16-net on the unit sphere for τ = 1/40. -/
def Net (A : Finset (Space d)) : Prop :=
  (∀ n ∈ A, ‖n‖ = 1) ∧
  ∀ e : Space d, ‖e‖ = 1 → ∃ n ∈ A, ‖e - n‖ ≤ (1 / 40 : ℝ) / 16

/-- The net of §4, chosen once in each dimension. Its cardinality depends only on d. -/
def fixedNet (d : ℕ) : {A : Finset (Space d) // Net A} := by
  refine Classical.indefiniteDescription (Net (d := d)) ?_
  obtain ⟨t, hts, ht, hcover⟩ :=
    (isCompact_sphere (0 : Space d) 1).finite_cover_balls (show 0 < (1 / 40 : ℝ) / 16 by norm_num)
  refine ⟨ht.toFinset, ?_, ?_⟩
  · intro n hn
    simpa only [Metric.mem_sphere, dist_zero_right] using hts (ht.mem_toFinset.mp hn)
  · intro e he
    have he' : e ∈ sphere (0 : Space d) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using he
    obtain ⟨n, hn, hne⟩ := Set.mem_iUnion₂.mp (hcover he')
    refine ⟨n, ht.mem_toFinset.mpr hn, ?_⟩
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hne).le

/-- A sequence of transition entries indexed by old state, new state and position. -/
abbrev Transitions (d : ℕ) := ℕ → Space d → Space d → Space d → ℝ

/-- State probabilities as functions of the level, the state and the position. -/
abbrev Marginals (d : ℕ) := ℕ → Space d → Space d → ℝ

/-- Markov transitions that are Lipschitz in space, with marginals starting at n₀. -/
def Chain (N : ℕ) (A : Finset (Space d)) (n₀ : Space d)
    (P : Transitions d) (ζ : Marginals d) : Prop :=
  (∀ n ∈ A, ∀ x, ζ 0 n x = if n = n₀ then 1 else 0) ∧
  ∀ k ∈ Finset.Icc 1 N, ∀ n ∈ A,
    (∀ m ∈ A, (∃ K : ℝ≥0, LipschitzWith K (P k n m)) ∧ ∀ x, 0 ≤ P k n m x) ∧
    (∀ x, (∑ m ∈ A, P k n m x) = 1) ∧
    ∀ x, ζ k n x = ∑ m ∈ A, ζ (k - 1) m x * P k m n x

/-- The change probability R_k, with R_1 fixed to one. -/
def changeCost (A : Finset (Space d)) (P : Transitions d) (ζ : Marginals d)
    (k : ℕ) (x : Space d) : ℝ :=
  if k = 1 then 1 else
    ∑ n ∈ A, ζ (k - 1) n x * (∑ m ∈ A, if m = n then 0 else P k n m x)

/-- The sum U_k of change probability and the scaled marginal average of row derivatives. -/
def cost (A : Finset (Space d)) (P : Transitions d) (ζ : Marginals d)
    (k : ℕ) (x : Space d) : ℝ :=
  changeCost A P ζ k x + scale k *
    ∑ n ∈ A, ζ (k - 1) n x * (∑ m ∈ A, ‖gradient (P k n m) x‖)

/-- The first weighted sum in Lemma 4.1, using actual suprema of marginal probabilities. -/
def badSum (N : ℕ) (A : Finset (Space d)) (μ : Derivative d)
    (θ : ℕ → Grid d → Space d) (ζ : Marginals d) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc 1 N, ∑' q : Grid d, ENNReal.ofReal (mass μ k q) *
    (∑ n ∈ A, if 1 / 4 < ‖n - θ k q‖ then
      (⨆ x ∈ neighborhood k q, ENNReal.ofReal (ζ k n x)) else 0)

/-- The second weighted sum, with 2^(j−k) times the essential supremum of U_j on Y_q. -/
def costSum (N : ℕ) (A : Finset (Space d)) (μ : Derivative d)
    (P : Transitions d) (ζ : Marginals d) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc 1 N, ∑' q : Grid d, ENNReal.ofReal (mass μ k q) *
    (∑ j ∈ Finset.Icc 1 k, ENNReal.ofReal (scale k / scale j) *
      essSup (fun x => ENNReal.ofReal (cost A P ζ j x)) (volume.restrict (neighborhood k q)))

/-- Lemma 4.1. There are spatially Lipschitz transitions with bounded cost and both
weighted sums controlled by the total variation of the given vector measure. -/
theorem lemma_4_1 (hd : 2 ≤ d) :
    let A := (fixedNet d).val
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (μ : Derivative d) (θ : ℕ → Grid d → Space d)
      (n₀ : Space d),
      1 ≤ N → μ.variation univ < ⊤ → (∃ K, IsCompact K ∧ μ.variation Kᶜ = 0) →
      (∀ k ∈ Finset.Icc 1 N, ∀ q, ‖θ k q‖ = 1 ∧ moment μ k q = mass μ k q • θ k q) →
      n₀ ∈ A →
      ∃ (P : Transitions d) (ζ : Marginals d), Chain N A n₀ P ζ ∧
        (∀ k ∈ Finset.Icc 1 N, ∀ᵐ x ∂volume, cost A P ζ k x ≤ C) ∧
        badSum N A μ θ ζ ≤ ENNReal.ofReal C * μ.variation univ ∧
        costSum N A μ P ζ ≤ ENNReal.ofReal C * μ.variation univ := by
  sorry

/-- The least positive level with s_N ≤ r₀. -/
def LastLevel (r₀ : ℝ) (N : ℕ) : Prop :=
  1 ≤ N ∧ scale N ≤ r₀ ∧ ∀ k : ℕ, 1 ≤ k → k < N → r₀ < scale k

/-- The compact radius range J_k with its common endpoints included. -/
def radii (r₀ : ℝ) (k : ℕ) : Set ℝ := Icc (scale k) (2 * scale k) ∩ Icc r₀ 1

/-- The finite maximum F_{1,N} of all single-scale signed suprema. -/
def finiteMax (F : Set (Pair d)) (r₀ : ℝ) (N : ℕ) (g : Space d → ℝ) (x : Space d) : ℝ :=
  sSup ((fun k => S F (radii r₀ k) g x) '' Icc 1 N)

/-- Proposition 5.1. The integral gradient bound is uniform in the lower radius,
the number of levels and the cardinality of the finite family. -/
theorem proposition_5_1 (hd : 2 ≤ d) (B ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Set (Pair d)) (g : Space d → ℝ) (r₀ : ℝ) (N : ℕ),
      Family B ρ δ F → F.Finite → Test g → r₀ ∈ Ioc 0 1 → LastLevel r₀ N →
      eLpNorm (gradient (finiteMax F r₀ N g)) 1 volume ≤
        ENNReal.ofReal C * eLpNorm (gradient g) 1 volume := by
  sorry

/-- The half-open cell Q_p attached to a grid point. -/
def cell (k : ℕ) (p : Grid d) : Set (Space d) :=
  {x | ∀ i : Fin d, node k p i ≤ x i ∧ x i < node k p i + scale k}

/-- Membership in the same-level neighborhood R_p of radius 20s_k in maximum norm. -/
def nearby (k : ℕ) (p q : Grid d) : Prop :=
  ∀ i : Fin d, |node k p i - node k q i| ≤ 20 * scale k

/-- The hat moment of the smooth vector density ∇g. -/
def smoothMoment (g : Space d → ℝ) (k : ℕ) (q : Grid d) : Space d :=
  ∫ x, hat k q x • gradient g x

/-- The unit coordinate vector in direction i. -/
def axis (i : Fin d) : Space d := WithLp.toLp 2 fun j => if j = i then 1 else 0

/-- The coordinate vectors and the tests for the same net as in Lemma 4.1. -/
def DirectionSet (V : Finset (Space d)) (u : Space d → Fin (d - 1) → Space d) : Prop :=
  let A := (fixedNet d).val
  (∀ n ∈ A, Frame n (u n)) ∧
  ∀ v, v ∈ V ↔ (∃ i : Fin d, v = axis i) ∨ ∃ n ∈ A, v ∈ directions n (u n)

/-- Families of scalar signed measures indexed by direction, level and grid point. -/
abbrev Pieces (d : ℕ) := Space d → ℕ → Grid d → Signed d

/-- A finite signed measure of one sign, either positive or negative. -/
def OneSign (m : Signed d) : Prop :=
  m.variation univ < ⊤ ∧
    ((∀ S : Set (Space d), MeasurableSet S → 0 ≤ m S) ∨
     (∀ S : Set (Space d), MeasurableSet S → m S ≤ 0))

/-- Remove the same mass from both Jordan parts, exhausting the smaller one.
A vanishing part contributes zero. -/
def cancelledPart (ν : Signed d) : Signed d :=
  let J := SignedMeasure.toJordanDecomposition ν
  let a := J.posPart.real univ
  let b := J.negPart.real univ
  (min a b / a) • J.posPart.toSignedMeasure - (min a b / b) • J.negPart.toSignedMeasure

/-- The finest input is the localized scalar derivative. Each preceding input
is the weighted sum of the next remainders, before taking its Jordan parts. -/
def CancellationRecursion (g : Space d → ℝ) (V : Finset (Space d)) (N : ℕ)
    (R β : Pieces d) : Prop :=
  ∀ v ∈ V, ∀ k ∈ Finset.Icc 1 N, ∀ q : Grid d, ∃ ν : Signed d,
    (∀ E : Set (Space d), MeasurableSet E →
      ν E = if k = N then ∫ x in E, hat k q x * inner ℝ v (gradient g x)
        else ∑' z : Grid d, hat k q (node (k + 1) z) * R v (k + 1) z E) ∧
    β v k q = cancelledPart ν ∧ R v k q = ν - β v k q

/-- The signed decomposition in §5, tested on all Borel sets. The coefficients λ_qz
are hat evaluations, hence the sum in z for each fixed pair of levels is finite. -/
def Cancellation (g : Space d → ℝ) (V : Finset (Space d)) (N : ℕ) (R β : Pieces d) : Prop :=
  ∀ v ∈ V, ∀ k ∈ Finset.Icc 1 N, ∀ q : Grid d,
    OneSign (R v k q) ∧ R v k q univ = inner ℝ v (smoothMoment g k q) ∧
    (β v k q).variation univ < ⊤ ∧ β v k q univ = 0 ∧
    (β v k q).variation (tsupport (hat k q))ᶜ = 0 ∧
    ∀ A : Set (Space d), MeasurableSet A →
      (∫ x in A, hat k q x * inner ℝ v (gradient g x)) =
        R v k q A + ∑ l ∈ Finset.Icc k N, ∑' z : Grid d, hat k q (node l z) * β v l z A

/-- Weighted cancellation charge D_p with weights 2^((k−l)/2). -/
def charge (V : Finset (Space d)) (N k : ℕ) (p : Grid d) (β : Pieces d) : ℝ :=
  ∑ v ∈ V, ∑' q : Grid d, if nearby k p q then
    ∑ l ∈ Finset.Icc k N, Real.sqrt (scale l / scale k) *
      (∑' z : Grid d, hat k q (node l z) * (β v l z).variation.real univ)
    else 0

/-- The sum of masses a_q over the neighborhood R_p. -/
def localMass (g : Space d → ℝ) (k : ℕ) (p : Grid d) : ℝ :=
  ∑' q : Grid d, if nearby k p q then ‖smoothMoment g k q‖ else 0

/-- A fixed smooth probability density supported in the unit ball. -/
def Mollifier (ψ : Space d → ℝ) : Prop :=
  Test ψ ∧ (∀ x, 0 ≤ ψ x) ∧ (∫ x, ψ x) = 1 ∧ tsupport ψ ⊆ closedBall 0 1

/-- The mollification H_k by the density dilated to scale s_k. -/
def smooth (ψ g : Space d → ℝ) (k : ℕ) (x : Space d) : ℝ :=
  ∫ y, g (x - scale k • y) * ψ y

/-- The oscillation v_k is the diameter of all G_l, H_l and upper endpoint W_l values
at levels from k to N. -/
def oscillation (F : Set (Pair d)) (r₀ : ℝ) (N k : ℕ) (ψ g : Space d → ℝ)
    (x : Space d) : ℝ :=
  Metric.diam {a : ℝ | ∃ l ∈ Icc k N,
    a = S F (radii r₀ l) g x ∨ a = smooth ψ g l x ∨ a = S F {2 * scale l} g x}

/-- Lemma 5.2 with the scalar cancellation construction of §5. The bound on
the total cancellation depends only on the dimension. The local estimate uses
the charge of the same pieces and the masses of the neighboring hats. -/
theorem lemma_5_2 (hd : 2 ≤ d) :
    ∃ Cβ : ℝ, 0 < Cβ ∧ ∀ (B ρ δ : ℝ), 0 < ρ → 0 < δ →
    ∀ ψ : Space d → ℝ, Mollifier ψ →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Set (Pair d)) (g : Space d → ℝ) (r₀ : ℝ) (N : ℕ)
      (V : Finset (Space d)) (u : Space d → Fin (d - 1) → Space d),
      Family B ρ δ F → F.Finite → Test g → r₀ ∈ Ioc 0 1 → LastLevel r₀ N →
      DirectionSet V u →
      ∃ R β : Pieces d, CancellationRecursion g V N R β ∧ Cancellation g V N R β ∧
        (∑ v ∈ V, ∑ l ∈ Finset.Icc 1 N, ∑' z : Grid d, (β v l z).variation univ) ≤
          ENNReal.ofReal Cβ * eLpNorm (gradient g) 1 volume ∧
        ∀ k ∈ Finset.Icc 1 N, ∀ p : Grid d,
          (∫ x in cell k p, ‖gradient (smooth ψ g k) x‖ + (scale k)⁻¹ *
            oscillation F r₀ N k ψ g x) ≤ C * (charge V N k p β + localMass g k p) := by
  sorry

end PTZ.R132
