module

public import Mathlib

/-! # Branching degrees in the Gilbert–Steiner problem
Statement targets for Hexagon 2612.08064v1. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Classical Topology RealInnerProductSpace

namespace PalomarGilbertSteiner

/-- The ambient Euclidean space. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A finite directed network on geometric points, with a mass assigned to each edge.
Only values of the mass function on the edge set are used. -/
structure Flow (d : ℕ) where
  /-- Oriented edges, with the tail first. -/
  edges : Finset (Space d × Space d)
  /-- Flow carried by an oriented edge. -/
  mass : Space d × Space d → ℝ

variable {d n : ℕ}

/-- Positive masses on a simple graph without loops or opposite orientations. -/
def Valid (G : Flow d) : Prop :=
  ∀ e ∈ G.edges, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ G.edges ∧ 0 < G.mass e

/-- The coefficient of the signed boundary measure at a given point. -/
def boundary (G : Flow d) (x : Space d) : ℝ :=
  ∑ e ∈ G.edges, ((if e.2 = x then G.mass e else 0) - (if e.1 = x then G.mass e else 0))

/-- The Gilbert cost at exponent p. -/
def cost (p : ℝ) (G : Flow d) : ℝ :=
  ∑ e ∈ G.edges, G.mass e ^ p * ‖e.1 - e.2‖

/-- Global minimality among all finite networks with the same signed boundary. -/
def Optimal (p : ℝ) (G : Flow d) : Prop :=
  Valid G ∧ ∀ F : Flow d, Valid F → boundary F = boundary G → cost p G ≤ cost p F

/-- The degree counts every incident edge once. -/
def degree (G : Flow d) (x : Space d) : ℕ :=
  (G.edges.filter fun e => e.1 = x ∨ e.2 = x).card

/-- The outgoing edges at a vertex. -/
def outgoing (G : Flow d) (x : Space d) : Finset (Space d × Space d) :=
  G.edges.filter fun e => e.1 = x

/-- A bound on the number of different outgoing masses and their largest ratio.
The value none removes the corresponding restriction. -/
def Restricted (H : Option ℕ) (R : Option ℝ) (G : Flow d) (x : Space d) : Prop :=
  let A := (outgoing G x).image G.mass
  (∀ h, H = some h → A.card ≤ h) ∧
  (∀ r, R = some r → ∀ a ∈ A, ∀ b ∈ A, a ≤ r * b)

/-- Allowed finite or unrestricted scale parameters. -/
def Allowed (H : Option ℕ) (R : Option ℝ) : Prop :=
  (∀ h, H = some h → 1 ≤ h) ∧ (∀ r, R = some r → 1 ≤ r)

/-- The possible degrees at a nonterminal branching vertex in any optimal flow. -/
def branchingDegrees (d : ℕ) (p : ℝ) : Set ℕ :=
  {k | 3 ≤ k ∧ ∃ (G : Flow d) (x : Space d), Optimal p G ∧
    boundary G x = 0 ∧ degree G x = k}

/-- A free star center has exactly one incoming edge and all other edges leave it. -/
def Center (G : Flow d) (x : Space d) : Prop :=
  3 ≤ degree G x ∧ boundary G x = 0 ∧
  ∃ s, (s, x) ∈ G.edges ∧ ∀ e ∈ G.edges, e = (s, x) ∨ e.1 = x

/-- Possible optimal star degrees with the source edge omitted, i.e. sink counts. -/
def sinkCounts (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) : Set ℕ :=
  {k | ∃ (G : Flow d) (x : Space d), Optimal p G ∧ Center G x ∧
    Restricted H R G x ∧ degree G x = k + 1}

/-- Possible source degrees in any optimal network having only one negative atom. -/
def sourceDegrees (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) : Set ℕ :=
  {k | ∃ (G : Flow d) (x : Space d), Optimal p G ∧ boundary G x < 0 ∧
    (∀ y, boundary G y < 0 → y = x) ∧ Restricted H R G x ∧ degree G x = k}

/-- An attained maximum in the interval from c times the scale to C times the scale. -/
def OrderBounds (c C scale : ℝ) (A : Set ℕ) : Prop :=
  ∃ k, IsGreatest A k ∧ c * scale ≤ (k : ℝ) ∧ (k : ℝ) ≤ C * scale

/-- The dimension factor d raised to the reciprocal of 2(1−p). -/
def D (d : ℕ) (p : ℝ) : ℝ := (d : ℝ) ^ (1 / (2 * (1 - p)))

/-- The effective number of mass scales in the asymptotic estimate. -/
def scaleCount (d : ℕ) (H : Option ℕ) (R : Option ℝ) : ℝ :=
  let z := Real.log d
  min z (min (H.elim z fun h => (h : ℝ)) (R.elim z fun r => 1 + Real.log r))

/-- Theorem 1.1. At fixed exponent the three maxima have order D log d.
The refined estimates hold simultaneously for all finite and infinite restrictions. -/
theorem fixed_exponent (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      OrderBounds c C (D d p * Real.log d) (branchingDegrees d p) ∧
      OrderBounds c C (D d p * Real.log d) ((fun n : ℕ => n + 1) '' sinkCounts d p none none) ∧
      OrderBounds c C (D d p * Real.log d) (sourceDegrees d p none none) ∧
      ∀ H R, Allowed H R →
        OrderBounds c C (D d p * scaleCount d H R) (sinkCounts d p H R) ∧
        OrderBounds c C (D d p * scaleCount d H R) (sourceDegrees d p H R) := by
  sorry

/-- Sink counts for stars with equal sink masses. -/
def equalCounts (d : ℕ) (p : ℝ) : Set ℕ := sinkCounts d p (some 1) (some 1)

/-- The maximum equal-mass sink count. Attainment is included in Theorem 1.2. -/
def N (d : ℕ) (p : ℝ) : ℕ := sSup (equalCounts d p)

/-- Feasible equal-mass counts as p varies over the entire open interval. -/
def allCounts (d : ℕ) : Set ℕ :=
  {k | ∃ p : ℝ, 1 / (Nat.cast (2:ℕ) : ℝ) < p ∧ p < 1 ∧ k ∈ equalCounts d p}

/-- Theorem 1.2. The equal-mass limit holds along every joint sequence,
with the stated finite-c crossover and the exponential rate for the supremum over p. -/
theorem joint_limit :
    (∀ (d : ℕ → ℕ) (a : ℕ → ℝ), Tendsto d atTop atTop →
      Tendsto a atTop (𝓝[>] 0) →
      Tendsto (fun i => ((N (d i) (1 - a i) : ℝ) ^ (2 * a i) - 1) /
        (a i * d i)) atTop (𝓝 1) ∧
      ∀ c : ℝ, 0 ≤ c → Tendsto (fun i => a i * (d i : ℝ)) atTop (𝓝 c) →
        Tendsto (fun i => Real.log (N (d i) (1 - a i)) / d i) atTop
          (𝓝 (if c = 0 then 1 / 2 else Real.log (1 + c) / (2 * c)))) ∧
    (∀ d : ℕ, 2 ≤ d → IsGreatest (allCounts d) (sSup (allCounts d)) ∧
      ∀ p : ℝ, 1 / 2 < p → p < 1 → IsGreatest (equalCounts d p) (N d p)) ∧
    Tendsto (fun d : ℕ => Real.log (Nat.cast (sSup (allCounts d)) : ℝ) / d) atTop (𝓝 (1 / 2)) := by
  sorry

/-- Unit directions and positive lengths and masses with distinct sink locations. -/
def SinkData (e : Fin n → Space d) (r m : Fin n → ℝ) : Prop :=
  (∀ i, ‖e i‖ = 1 ∧ 0 < r i ∧ 0 < m i) ∧ Function.Injective (fun i => r i • e i)

/-- The star with center at zero and a source situated at zero or at another point s.
A zero-flow connection contributes no edge. -/
def star (s : Space d) (e : Fin n → Space d) (r m : Fin n → ℝ) : Flow d :=
  let A := Finset.univ.image (fun i => ((0 : Space d), r i • e i))
  { edges := if s = 0 ∨ ∑ i, m i = 0 then A else insert (s, 0) A
    mass := fun z => if z.2 = 0 then ∑ i, m i
      else ∑ i, if z.2 = r i • e i then m i else 0 }

/-- The subset inequalities for the weighted sums of outgoing directions. -/
def SubsetTests (p : ℝ) (e : Fin n → Space d) (m : Fin n → ℝ) : Prop :=
  ∀ I : Finset (Fin n), ‖∑ i ∈ I, (m i ^ p) • e i‖ ≤ (∑ i ∈ I, m i) ^ p

/-- Lemma 2.1. A free center requires balance and every subset inequality.
A center which is itself the source requires just the subset inequalities. -/
theorem star_criterion (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1) (e : Fin n → Space d)
    (r m : Fin n → ℝ) (h : SinkData e r m) :
    (∀ (u : Space d) (t : ℝ), ‖u‖ = 1 → 0 < t → (∀ i, (-t) • u ≠ r i • e i) →
      (Optimal p (star ((-t) • u) e r m) ↔
        (∑ i, (m i ^ p) • e i) = ((∑ i, m i) ^ p) • u ∧ SubsetTests p e m)) ∧
    (Optimal p (star 0 e r m) ↔ SubsetTests p e m) := by
  sorry

/-- The explicit number of dyadic mass classes in the degree bound. -/
def L (d : ℕ) (p : ℝ) : ℝ :=
  1 + ((⌈(1 - p)⁻¹ * Real.logb (Nat.cast (2:ℕ) : ℝ) ((Nat.cast (2:ℕ) : ℝ) * p * d)⌉ : ℤ) : ℝ)

/-- The explicit constant multiplying dimension in the degree bound. -/
def C (p : ℝ) : ℝ := (Nat.cast (2:ℕ) : ℝ) ^ ((Nat.cast (2:ℕ) : ℝ) * p + 1) * ((Nat.cast (2:ℕ) : ℝ) * p + 1) / ((Nat.cast (2:ℕ) : ℝ) * p - 1)

/-- The refined number of classes for the outgoing degree estimate. -/
def classes (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) : ℝ :=
  let z := L d p
  min z (min (H.elim z fun h => (h : ℝ))
    (R.elim z fun r => 1 + ((⌈Real.logb (Nat.cast (2:ℕ) : ℝ) r⌉ : ℤ) : ℝ)))

/-- Proposition 2.2. Every vertex has the explicit degree bound. The restricted
outgoing degree uses the smaller of the three class counts. -/
theorem degree_bound (hd : 1 ≤ d) (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1)
    (G : Flow d) (hg : Optimal p G) (x : Space d) :
    let A := (C p * d) ^ (1 / (2 * (1 - p)))
    (degree G x : ℝ) ≤ L d p * A ∧
      ∀ H R, Allowed H R → Restricted H R G x →
        ((outgoing G x).card : ℝ) ≤ classes d p H R * A := by
  sorry

/-- Mass at zero-based level r, corresponding to level r+1 in the paper. -/
def weight (r : ℕ) : ℝ := (Nat.cast (2:ℕ) : ℝ)⁻¹ ^ (r + 1)

/-- Total mass of one representative per level from r through M−1. -/
def tail (M r : ℕ) : ℝ := ∑ j ∈ Finset.Ico r M, weight j

/-- The smaller fraction of the two pieces of a split level. -/
def fraction (t : ℝ) : ℝ := min t (1 - t)

/-- Lemma 3.1. Both transverse deficits have uniform positive constants
for all choices of the number of levels and the selected fractions. -/
theorem axial_gap (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ (M : ℕ) (φ : Fin M → ℝ),
      (∀ r, 0 ≤ φ r ∧ φ r ≤ 1) →
      let Φ := ∑ r : Fin M, weight r.val * φ r
      let P := ∑ r : Fin M, (tail M r.val ^ p - tail M (r.val + 1) ^ p) * φ r
      δ * (∑ r : Fin M, weight r.val ^ p * fraction (φ r)) ≤ Φ ^ p - P ∧
      κ * (∑ r : Fin M, weight r.val * fraction (φ r)) ^ (2 * p) ≤ Φ ^ (2 * p) - P ^ 2 := by
  sorry

/-- A signed sum of s distinct unit vectors from a level of K/2 underlying vectors,
satisfying the signed-sum estimate of Section 3. -/
def SignedSum (q K s : ℕ) (C₀ : ℝ) (Z : Space q) : Prop :=
  (∃ (v : Fin (K / 2) → Space q) (I : Finset (Fin (K / 2))) (ε : Fin (K / 2) → ℝ),
    (∀ i, ‖v i‖ = 1) ∧ I.card = s ∧ (∀ i ∈ I, |ε i| = 1) ∧ Z = ∑ i ∈ I, ε i • v i) ∧
  ‖Z‖ ≤ C₀ * (Real.sqrt s + (s : ℝ) / Real.sqrt q * Real.sqrt (Real.log (Real.exp 1 * K / s)))

/-- Lemma 3.2. For any fixed absolute signed-sum constant the size threshold and
small prefactor work uniformly in the transverse dimension and number of levels. -/
theorem signed_sum (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1)
    (C₀ η : ℝ) (hc : 0 < C₀) (he : 0 < η) :
    ∃ (s₀ : ℕ) (b₀ : ℝ), 1 ≤ s₀ ∧ 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∀ (q M : ℕ), 1 ≤ q →
      let K := 2 * ⌊b * D q p / 2⌋₊
      ∀ (s : Fin M → ℕ) (Z : Fin M → Space q),
        (∀ r, (s r = 0 ∨ s₀ ≤ s r) ∧ SignedSum q K (s r) C₀ (Z r)) →
        (∑ r : Fin M, weight r.val ^ p * ‖Z r‖) ≤ η * (∑ r : Fin M, weight r.val * s r) ^ p := by
  sorry

/-- Directions for the one-level construction with the transverse cross-polytope. -/
def crossDirection (p : ℝ) (u : Space d) (v : Fin (d - 1) → Space d)
    (i : Fin (2 * (d - 1))) : Space d :=
  let h := ((2 * (d - 1) : ℕ) : ℝ) ^ (p - 1)
  let w := ∑ j : Fin (d - 1),
    if i.val = j.val then v j else if i.val = d - 1 + j.val then -v j else 0
  h • u + Real.sqrt (1 - h ^ 2) • w

/-- Corollary 4.1. The antipodal orthonormal construction is an optimal star of
degree 2d−1 exactly in the stated parameter region. -/
theorem cross_polytope (hd : 4 ≤ d) (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1)
    (u : Space d) (hu : ‖u‖ = 1) (v : Fin (d - 1) → Space d)
    (hv : Orthonormal ℝ v) (hperp : ∀ j, ⟪u, v j⟫ = 0) :
    let G := star (-u) (crossDirection p u v) (fun _ => 1) (fun _ => 1)
    (Optimal p G ∧ degree G 0 = 2 * d - 1) ↔
      ((d : ℝ) - 2) * (2 * (d : ℝ) - 2) ^ (-2 * (1 - p)) ≤
        ((d : ℝ) - 1) ^ (2 * p - 1) - 1 := by
  sorry

/-- The unit sphere in transverse dimension q. -/
abbrev Sphere (q : ℕ) := Metric.sphere (0 : Space q) 1

/-- Uniform probability measure on the unit sphere for positive q. -/
def uniform (q : ℕ) : Measure (Sphere q) :=
  let σ := (volume : Measure (Space q)).toSphere
  (σ Set.univ)⁻¹ • σ

/-- Positive part of a centered, scaled directional observation. -/
def observation {q : ℕ} (v : Space q) (b : ℝ) (w : Space q) : ℝ :=
  max (Real.sqrt q * (∑ j : Fin q, v.ofLp j * w.ofLp j) - b) 0

/-- Probability of the simultaneous estimate for all directions and thresholds.
Each independent sample contributes both itself and its antipode. -/
def empiricalProbability (q n : ℕ) (B ξ : ℝ) : ℝ :=
  let μ := Measure.pi (fun _ : Fin (n / 2) => uniform q)
  (μ {w | ∀ (v : Space q) (b : ℝ), ‖v‖ = 1 → |b| ≤ B →
      (∑ i, (observation v b (w i) + observation v b (-(w i : Space q)))) / n ≤
       (∫ z : Sphere q, observation v b z ∂uniform q) + ξ}).toReal

/-- Lemma 4.2. For even superpolynomial sample sizes the uniform empirical
positive-part estimate holds with probability tending to one. -/
theorem empirical_positive_part (q n : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hn : ∀ i, Even (n i)) (hg : Tendsto (fun i => Real.log (n i) / Real.log (q i)) atTop atTop)
    (B ξ : ℝ) (hb : 0 < B) (hx : 0 < ξ) :
    Tendsto (fun i => empiricalProbability (q i) (n i) B ξ) atTop (𝓝 1) := by
  sorry

end PalomarGilbertSteiner
