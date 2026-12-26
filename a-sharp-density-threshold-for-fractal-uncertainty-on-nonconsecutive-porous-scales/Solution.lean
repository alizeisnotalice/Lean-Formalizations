module

public import R493.PaperSurvival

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

/-- H_L uses only the actual B-indices in (i, i+L]. -/
def windowCount (A B : Finset ℕ) (K L : ℕ) : ℕ :=
  (A.filter fun i => K ≤ (B ∩ Finset.Ioc i (i + L)).card).card

lemma localNorm_eq (f : Signal d) (X : Set (Space d)) :
    localNorm f X = R493.regionNorm X f := by
  unfold localNorm
  rw [← R493.regionNorm_sq_integral X f]
  exact Real.sqrt_sq (show 0 ≤ R493.regionNorm X f from Real.sqrt_nonneg _)

namespace MainBridge

open Filter

set_option maxHeartbeats 1200000

/-- An open hole misses the closure too. This lets us use the Borel-set
estimate even when the initial sets are only Lebesgue measurable. -/
lemma closed_good {ν : ℝ} {N : ℕ} {X Y : Set (Space d)} {A B : Finset ℕ}
    (h : Good ν N X Y A B) :
    R493.GoodScales ν N (closure X) (closure Y) A B := by
  rcases h with ⟨_, _, _, hA, hB, hX, hY⟩
  refine ⟨hA, hB, ?_, ?_⟩
  · intro i hi x
    obtain ⟨z, hz, hdis⟩ := hX i hi x
    exact ⟨z, hz, hdis.closure_right Metric.isOpen_ball⟩
  · intro j hj x e he
    obtain ⟨s, hs, hsub, hdis⟩ := hY j hj x e he
    exact ⟨s, hs, hsub, hdis.closure_right Metric.isOpen_ball⟩

lemma decay (hd : 1 ≤ d) {ν : ℝ} (hν : ν ∈ Set.Ioo 0 (1 / 4)) : Decay d ν := by
  intro η hη _
  obtain ⟨C, β, hC, hβ, hbound⟩ :=
    R493.paper_R493_upper d hd ν η hν.1 hν.2 hη
  refine ⟨C, β, hC, hβ, ?_⟩
  intro a b ha hb hab N X Y A B hGood hDens f hf
  have hfreq : R493.FreqSupport f (closure Y) := by
    unfold BandLimited at hf
    unfold R493.FreqSupport
    filter_upwards [hf] with ξ hξ
    exact fun h => hξ (fun hy => h (subset_closure hy))
  rw [localNorm_eq]
  refine (R493.regionNorm_mono (show X ⊆ closure X from subset_closure) f).trans ?_
  exact hbound a b ha.1 ha.2 hb.1 hb.2 hab N hGood.1 (closure X) (closure Y)
    isClosed_closure.measurableSet isClosed_closure.measurableSet A B
    (closed_good hGood) hDens.1 hDens.2 f hfreq

/-- On the open complement of a closed frequency set the continuous
Schwartz transform vanishes everywhere as soon as it vanishes a.e. -/
lemma tsupport_fourier_subset (f : Test d) {Y : Set (Space d)} (hY : IsClosed Y)
    (hf : R493.FreqSupport (R493.schwartzEmbed d f) Y) :
    tsupport (𝓕 f : Test d) ⊆ Y := by
  change ∀ᵐ ξ ∂(volume : Measure (Space d)), ξ ∉ Y →
    (𝓕 (f.toLp 2 volume) : Signal d) ξ = 0 at hf
  rw [SchwartzMap.toLp_fourier_eq] at hf
  let g : Test d := 𝓕 f
  have hae : (g : Space d → ℂ) =ᵐ[(volume : Measure (Space d)).restrict Yᶜ]
      (fun _ => (0 : ℂ)) := by
    apply (ae_restrict_iff' hY.isOpen_compl.measurableSet).mpr
    filter_upwards [hf, g.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ he
    intro hξY
    exact he.symm.trans (hξ hξY)
  have hzero := Measure.eqOn_open_of_ae_eq hae hY.isOpen_compl
    g.continuous.continuousOn continuous_const.continuousOn
  change closure (Function.support (g : Space d → ℂ)) ⊆ Y
  refine closure_minimal ?_ hY
  intro ξ hξ
  by_contra h
  exact (Function.mem_support.mp hξ) (hzero h)

lemma sharpness (hd : 1 ≤ d) {ν : ℝ} (hν : ν ∈ Set.Ioo 0 (1 / 4)) :
    Sharpness d ν := by
  intro a b ha hb hab
  obtain ⟨c, hc, hw⟩ :=
    R493.paper_R493_sharp d hd ν a b hν.1 hν.2 ha.1 ha.2 hb.1 hb.2 hab
  refine ⟨c, hc, ?_⟩
  intro N hN
  obtain ⟨s, t, hs, ht, hX, hY, A, B, hG, haN, hbN, f, hf, hfreq, hratio⟩ := hw N hN
  have hn : 0 < ‖R493.schwartzEmbed d f‖ := by
    have hinj : Function.Injective (R493.schwartzEmbed d) :=
      SchwartzMap.injective_toLp (E := Space d) (F := ℂ) (p := 2) (by norm_num) volume
    apply norm_pos_iff.mpr
    intro hz
    exact hf (hinj (hz.trans (map_zero (R493.schwartzEmbed d)).symm))
  refine ⟨0, 0, s, t, hs, ht, isCompact_closedBall _ _, isCompact_closedBall _ _,
    hX, hY, A, B, f, ?_, ⟨haN, hbN⟩, hf, ?_, hn, ?_⟩
  · exact ⟨hN, Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet, hG⟩
  · exact tsupport_fourier_subset f Metric.isClosed_closedBall hfreq
  · rw [localNorm_eq]
    exact (div_eq_iff hn.ne').mpr hratio

end MainBridge

/-- Theorem 1.1, including the converse on the equality line and at both endpoints. -/
theorem theorem_1_1 (d : ℕ) (hd : 1 ≤ d) (ν : ℝ) (hν : ν ∈ Set.Ioo 0 (1 / 4)) :
    Decay d ν ∧ Sharpness d ν := by
  exact ⟨MainBridge.decay hd hν, MainBridge.sharpness hd hν⟩

section BFBridge

set_option maxHeartbeats 1800000

lemma cell_eq (k : Lattice d) : cell k = R493.latticeCell k := by
  ext x
  change (∀ i, -(1 / 2 : ℝ) ≤ x i - (k i : ℝ) ∧ x i - (k i : ℝ) < 1 / 2) ↔
    ∀ i, (k i : ℝ) - 1 / 2 ≤ x i ∧ x i < (k i : ℝ) + 1 / 2
  constructor
  · intro h i
    obtain ⟨hl, hu⟩ := h i
    constructor <;> linarith
  · intro h i
    obtain ⟨hl, hu⟩ := h i
    constructor <;> linarith

/-- Keep the empty-set clause when passing to real-valued distance. -/
lemma cthickening_eq (S : Set (Space d)) : cthickening 1 S = R493.bufferedSet S 1 := by
  by_cases hS : S.Nonempty
  · ext x
    change x ∈ cthickening 1 S ↔ S.Nonempty ∧ infDist x S ≤ 1
    rw [Metric.mem_cthickening_iff, and_iff_right hS]
    exact ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hS) zero_le_one
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Metric.cthickening_empty]
    ext x
    simp [R493.bufferedSet]

namespace ChainTransport

/-- No sign condition is imposed on unused values of the sequence. -/
lemma offset_nonneg {J m : ℕ} {u : ℕ → ℤ} (hu : Separated J m u) :
    ∀ j : ℕ, j < J → 0 ≤ u (j + 1) := by
  intro j hj
  induction j with
  | zero => exact le_trans (Int.natCast_nonneg m) hu.1
  | succ j ih =>
    have hp := ih (by omega)
    have h := hu.2 (j + 1) (by omega) (by omega)
    change 0 ≤ u (j + 1 + 1)
    omega

def shifted (u : ℕ → ℤ) (j : ℕ) : ℕ := (u (j + 1)).toNat

lemma power_eq {J m : ℕ} {u : ℕ → ℤ} (hu : Separated J m u) {j : ℕ} (hj : j < J) :
    (2 : ℝ) ^ shifted u j = (2 : ℝ) ^ u (j + 1) := by
  unfold shifted
  rw [← zpow_natCast, Int.toNat_of_nonneg (offset_nonneg hu j hj)]

lemma cost_eq (d : ℕ) (δ : ℝ) {J m : ℕ} {u : ℕ → ℤ} (hu : Separated J m u) :
    cost d δ J u =
      R493.actualChainCost (1 + Real.sqrt d) (1 + δ / 2) (shifted u) J := by
  symm
  unfold R493.actualChainCost R493.chainPrefix cost
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩
  · intro a _ b _ h
    exact Nat.succ.inj h
  · intro i hi
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    unfold R493.chainScale
    rw [power_eq hu (Finset.mem_range.mp hj)] <;> rfl

lemma single {ν c C H δ : ℝ} (hν : 0 < ν) (hc : 0 < c) (hC : 0 < C) (hH : 0 < H)
    (hδ : δ ∈ Set.Ioo 0 (1 / 16)) (hBF : R493.BFLocalEstimate d ν c C H δ) :
    SingleScale d ν c C H δ := by
  refine ⟨hc, hC, hH, hδ, ?_⟩
  intro S R ρ hR hρR hS g hg y
  have hRpos : 0 < R := lt_of_lt_of_le (div_pos (by norm_num) hν) hR
  have hρ : 0 < ρ := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hRpos.le)) (hH.trans_le hρR)
  rw [cthickening_eq] at hg
  rw [localNorm_eq, localNorm_eq]
  exact hBF S R ρ hR hρR hρ hS g hg y

/-- The least terminal index precedes the tolerance. The separation comes
from the proved chain estimate with this exact index. -/
lemma chain {ν c C H δ : ℝ} (hν : 0 < ν) (hc : 0 < c) (hC : 0 < C) (hH : 0 < H)
    (hδ : δ ∈ Set.Ioo 0 (1 / 16)) (hBF : R493.BFLocalEstimate d ν c C H δ) :
    ∃ (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ), Chain d ν C δ J m := by
  classical
  have hleast : ∀ r : ℝ, 0 < r →
      ∃ n : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ radius d δ k ≤ r} n := by
    intro r hr
    have h : ∃ k : ℕ, 1 ≤ k ∧ radius d δ k ≤ r :=
      R493.chainRadius_exists (1 + Real.sqrt d) (1 + δ / 2) r
        (by positivity) (by linarith [hδ.1]) hr
    refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
    intro k hk
    exact Nat.find_min' h hk
  choose! J hJ using hleast
  have hall := fun (r : ℝ) (hr : 0 < r) (ε : ℝ) (he : 0 < ε) =>
    R493.actualChain_for_J d ν c C H δ r ε hν hc hC.le hH hδ.1 hr he hBF
      (J r) (hJ r hr).1.1 (hJ r hr).1.2
  choose! m hm hbound using hall
  refine ⟨J, m, hC, hδ, ?_⟩
  intro r hr
  refine ⟨hJ r hr.1, ?_⟩
  intro ε he
  refine ⟨hm r hr.1 ε he.1, ?_⟩
  intro u hu S hS k x hx g hg
  have hfirst : m r ε ≤ shifted u 0 := by
    have h := hu.1
    change m r ε ≤ (u 1).toNat
    omega
  have hsep : ∀ j, j + 1 < J r → shifted u j + m r ε ≤ shifted u (j + 1) := by
    intro j hj
    have hpos := offset_nonneg hu j (by omega)
    have h := hu.2 (j + 1) (by omega) hj
    unfold shifted
    omega
  have hpor : ∀ j < J r, R493.LinePorous S ν ((2 : ℝ) ^ shifted u j) := by
    intro j hj
    rw [power_eq hu hj]
    exact hS (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩)
  rw [cthickening_eq] at hg
  rw [cell_eq] at hx
  rw [cell_eq, localNorm_eq, localNorm_eq, cost_eq d δ hu]
  have houter := R493.latticeCell_outerBall k x (hx (Metric.mem_ball_self hr.1))
  exact (R493.regionNorm_mono houter g).trans
    (hbound r hr.1 ε he.1 S (shifted u) hfirst hsep hpor g hg x)

end ChainTransport

theorem bf_chain (d : ℕ) (hd : 1 ≤ d) (ν : ℝ) (hν : ν ∈ Set.Ioo 0 (1 / 4)) :
    ∃ (c C H δ : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ),
      SingleScale d ν c C H δ ∧ Chain d ν C δ J m := by
  obtain ⟨c, C, H, δ, hc, hC, hH, hδ, hδ', hBF⟩ :=
    R493.BF_single_scale_proved d hd ν hν.1 hν.2
  obtain ⟨J, m, hchain⟩ := ChainTransport.chain hν.1 hc hC hH ⟨hδ, hδ'⟩ hBF
  exact ⟨c, C, H, δ, J, m, ChainTransport.single hν.1 hc hC hH ⟨hδ, hδ'⟩ hBF, hchain⟩

/-- Lemma 2.1. -/
theorem lemma_2_1 (d : ℕ) (hd : 1 ≤ d) (ν : ℝ) (hν : ν ∈ Set.Ioo 0 (1 / 4)) :
    ∃ (C δ : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ), Chain d ν C δ J m := by
  obtain ⟨_, C, _, δ, J, m, _, hchain⟩ := bf_chain d hd ν hν
  exact ⟨C, δ, J, m, hchain⟩

end BFBridge

lemma cells_eq (G : Set (Lattice d)) : cells G = R493.cellUnion G := by
  unfold cells R493.cellUnion
  simp_rw [cell_eq]

lemma holes_eq (G : Set (Lattice d)) (x : Lattice d → Space d) (r : ℝ) :
    holes G x r = R493.holeUnion G x r := rfl

lemma mass_eq (F : Set (Space d)) (t : ℝ) (f : Signal d) (D : Set (Space d)) :
    mass F t f D = ∫ x in D, R493.weightedDensity F t f x := by
  unfold mass R493.weightedDensity R493.distanceWeight
  simp only [div_eq_inv_mul]

lemma mass_univ_eq (F : Set (Space d)) (t : ℝ) (f : Signal d) :
    mass F t f Set.univ = R493.weightedMass F t f := by
  rw [mass_eq, setIntegral_univ] <;> rfl

namespace Localization

open Filter
open scoped Classical
set_option maxHeartbeats 2400000

/-- A dilation of a unit-band Schwartz function has Fourier support in
the closed ball whose radius is the dilation factor. -/
lemma dilate_support (φ : Test d) (hφ : ∀ ξ, 1 < ‖ξ‖ → 𝓕 (⇑φ) ξ = 0)
    (t : ℝ) (ht : 0 < t) :
    let D := R493.dilationChange (d := d) t ht.ne'
    let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D φ
    tsupport (𝓕 ψ : Test d) ⊆ closedBall 0 t := by
  let D := R493.dilationChange (d := d) t ht.ne'
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D φ
  change closure (Function.support (⇑(𝓕 ψ : Test d))) ⊆ closedBall 0 t
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro ξ hξ
  by_contra hout
  have hlt : t < ‖ξ‖ := by
    apply lt_of_not_ge
    intro h
    exact hout (by rw [Metric.mem_closedBall, dist_zero_right]; exact h)
  have hlarge : 1 < ‖R493.actualDualChange D ξ‖ := by
    unfold D
    rw [R493.dilationDual_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact (lt_inv_mul_iff₀ ht).mpr (by simpa using hlt)
  apply Function.mem_support.mp hξ
  change 𝓕 (fun x => φ (D x)) ξ = 0
  rw [R493.fourier_comp_actualLinearChange D φ ξ, hφ _ hlarge, mul_zero]

/-- Shrink the unit Fourier band by a factor of four. The support then
lies strictly inside the prescribed open half-ball. -/
theorem cutoff_exists (d : ℕ) : ∃ φ : Test d, Cutoff φ := by
  obtain ⟨φ, hband, hlo⟩ := R493.cutoff_exists d
  let t : ℝ := 1 / 4
  have ht : 0 < t := by norm_num [t]
  let D := R493.dilationChange (d := d) t ht.ne'
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D φ
  have hs : tsupport (𝓕 ψ : Test d) ⊆ closedBall 0 t := dilate_support φ hband t ht
  refine ⟨ψ, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Metric.closedBall_subset_ball (by norm_num [t])), ?_⟩
  intro x hx
  rw [PalomarR493.cell_eq] at hx
  have hz : R493.latticePoint (0 : Lattice d) = 0 := by
    ext j
    change ((0 : ℤ) : ℝ) = 0
    exact Int.cast_zero
  have hb := R493.latticeCell_norm_bound _ x hx
  rw [hz, sub_zero] at hb
  change 1 ≤ ‖φ (D x)‖
  apply hlo
  unfold D
  rw [R493.dilationChange_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact (mul_le_of_le_one_left (norm_nonneg _) (show t ≤ 1 by norm_num [t])).trans hb

/-- The aggregation estimate uses a lower bound on a circumscribed ball.
Dilate the supplied cutoff so that this ball maps into the central cell. -/
lemma prepare (φ : Test d) (hφ : Cutoff φ) :
    ∃ ψ : Test d, (∀ ξ, 1 < ‖ξ‖ → 𝓕 (⇑ψ) ξ = 0) ∧
      ∀ x : Space d, ‖x‖ ≤ Real.sqrt d / 2 → 1 ≤ ‖ψ x‖ := by
  let t := (1 + Real.sqrt (d : ℝ))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg (d : ℝ)])
  let D := R493.dilationChange (d := d) t ht.ne'
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D φ
  have hband : ∀ ξ, 1 < ‖ξ‖ → 𝓕 (⇑φ) ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have hs : ξ ∈ Function.support (⇑(𝓕 φ : Test d)) := hn
    have hb := hφ.2.1 (subset_closure hs)
    rw [Metric.mem_ball, dist_zero_right] at hb
    linarith
  have hs : tsupport (𝓕 ψ : Test d) ⊆ closedBall 0 t := dilate_support φ hband t ht
  refine ⟨ψ, ?_, ?_⟩
  · intro ξ hξ
    by_contra hn
    have hmem : ξ ∈ Function.support (⇑(𝓕 ψ : Test d)) := hn
    have hb := hs (subset_closure hmem)
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    linarith
  · intro x hx
    change 1 ≤ ‖φ (D x)‖
    apply hφ.2.2
    have hsmall : ‖D x‖ < 1 / 2 := by
      unfold D
      rw [R493.dilationChange_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      unfold t
      exact (inv_mul_lt_iff₀ (by positivity : 0 < 1 + Real.sqrt (d : ℝ))).mpr (by linarith)
    intro j
    have hcoord := (PiLp.norm_apply_le (D x) j).trans_lt hsmall
    rw [Real.norm_eq_abs, abs_lt] at hcoord
    change D x j - ((0 : ℤ) : ℝ) ∈ Set.Ico (-(1 / 2)) (1 / 2)
    rw [Int.cast_zero, sub_zero]
    exact ⟨hcoord.1.le, hcoord.2⟩

lemma exp_inv_sq (C E : ℝ) : Real.exp (-2 * C * E) = (Real.exp (C * E) ^ 2)⁻¹ := by
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  push_cast
  ring

lemma square_forms (D U M P C E ε : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hP : 0 < P) (he : 0 ≤ ε)
    (h : Real.sqrt D ≤ P * Real.exp (C * E) * Real.sqrt U + P * ε * Real.sqrt M) :
    (P ^ 2)⁻¹ * Real.exp (-2 * C * E) * (max (Real.sqrt D - P * ε * Real.sqrt M) 0) ^ 2 ≤ U ∧
    (D = M → ε = 1 / (2 * P) → (4 * P ^ 2)⁻¹ * Real.exp (-2 * C * E) * M ≤ U) := by
  rw [exp_inv_sq]
  constructor
  · have hh := R493.massSquare_partial D U M P (Real.exp (C * E)) ε hD hU hM hP
      (Real.exp_pos _) he h
    rwa [max_comm, div_eq_mul_inv, mul_inv, mul_comm] at hh
  · intro hDM heP
    rw [hDM, heP] at h
    have hh := R493.massSquare_all U M P (Real.exp (C * E)) hU hM hP (Real.exp_pos _) h
    rwa [div_eq_mul_inv, mul_inv, mul_comm] at hh

/-- The factor is fixed by the lattice overlap estimate before any
porosity parameter is supplied. Every admissible chain can then be used. -/
lemma constant_for (φ : Test d) (hφ : Cutoff φ) :
    ∃ P : ℝ, 1 ≤ P ∧
      ∀ (ν C δ : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ), Chain d ν C δ J m →
        Weighted d ν C δ P J m := by
  obtain ⟨ψ, hband, hlo⟩ := prepare φ hφ
  obtain ⟨B, hB, hoverlap⟩ := R493.weightedLattice_bound ψ
  let P := Real.sqrt ((1 + Real.sqrt (d : ℝ) / 2) * B)
  have hP : 1 ≤ P := by
    unfold P
    apply (Real.le_sqrt (by norm_num : 0 ≤ (1 : ℝ)) (by positivity)).2
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hP' : 0 < P := by linarith
  refine ⟨P, hP, ?_⟩
  intro ν C δ J m hchain r hr ε he v hsep S hpor F _ G z hz f hf
  let U (k : Lattice d) := if k ∈ G then ball (z k) r else ∅
  let E := cost d δ (J r) v
  let L := Real.exp (C * E)
  have hU : ∀ k, MeasurableSet (U k) := by
    intro k
    unfold U
    split <;> simp [Metric.isOpen_ball.measurableSet]
  have hsub : ∀ k, U k ⊆ R493.latticeCell k := by
    intro k
    by_cases hk : k ∈ G
    · rw [← PalomarR493.cell_eq]
      simpa only [U, if_pos hk] using hz k hk
    · simp [U, hk]
  have hlocal : ∀ k ∈ G,
      let ψk := R493.translateSchwartz (R493.latticePoint k) ψ
      let fk := R493.boundedMul (R493.schwartzBounded ψk) f
      R493.regionNorm (R493.latticeCell k) fk ≤
        L * R493.regionNorm (U k) fk + ε * ‖fk‖ := by
    intro k hk
    let ψk := R493.translateSchwartz (R493.latticePoint k) ψ
    let fk := R493.boundedMul (R493.schwartzBounded ψk) f
    have hbandk : ∀ ξ, 1 < ‖ξ‖ → 𝓕 (⇑ψk) ξ = 0 := by
      intro ξ hξ
      unfold ψk
      rw [R493.translateSchwartz_fourier, hband ξ hξ, mul_zero]
    have hfk : BandLimited fk (cthickening 1 S) := by
      rw [PalomarR493.cthickening_eq]
      exact R493.frequencyLocalization (S := S) 1 ψk hbandk f hf
    have h := ((hchain.2.2 r hr).2 ε he).2 v hsep S hpor k (z k) (hz k hk) fk hfk
    rw [PalomarR493.localNorm_eq, PalomarR493.localNorm_eq, PalomarR493.cell_eq] at h
    change R493.regionNorm (R493.latticeCell k) fk ≤ L * R493.regionNorm (U k) fk + ε * ‖fk‖
    simpa only [U, if_pos hk] using h
  have hsum := R493.weighted_partial_receiver ψ B hB hlo hoverlap F f G U hU hsub L ε
    (Real.exp_pos _).le he.1.le hlocal
  have hholes : (⋃ k ∈ G, U k) = R493.holeUnion G z r := by
    ext x
    simp [U, R493.holeUnion]
  dsimp only at hsum
  rw [hholes] at hsum
  let D := mass F 1 f (cells G)
  let V := mass F 1 f (holes G z r)
  let M := mass F 1 f Set.univ
  have hD : 0 ≤ D := by
    unfold D
    rw [mass_eq, cells_eq]
    exact setIntegral_nonneg (R493.cellUnion_measurable G)
      (fun x _ => R493.weightedDensity_nonneg F (by norm_num) f x)
  have hV : 0 ≤ V := by
    unfold V
    rw [mass_eq, PalomarR493.holes_eq]
    exact setIntegral_nonneg (R493.holeUnion_measurable G z r)
      (fun x _ => R493.weightedDensity_nonneg F (by norm_num) f x)
  have hM : 0 ≤ M := by
    unfold M
    rw [PalomarR493.mass_univ_eq]
    exact R493.weightedMass_nonneg F (by norm_num) f
  have hroot : Real.sqrt D ≤ P * Real.exp (C * E) * Real.sqrt V + P * ε * Real.sqrt M := by
    unfold D V M
    rw [PalomarR493.mass_univ_eq, mass_eq, mass_eq, cells_eq, PalomarR493.holes_eq]
    exact hsum
  have hs := square_forms D V M P C E ε hD hV hM hP' he.1.le hroot
  refine ⟨hroot, hs.1, ?_⟩
  intro hG hε
  refine hs.2 ?_ hε
  have hcov : cells G = Set.univ := by
    rw [hG, cells_eq]
    simpa [R493.cellUnion] using (R493.latticeCell_cover (d := d))
  unfold D M
  rw [hcov]

theorem exists_constants (d : ℕ) :
    ∃ P : Test d → ℝ, (∀ φ : Test d, Cutoff φ → 1 ≤ P φ) ∧
      ∀ (ν C δ : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ), Chain d ν C δ J m →
        ∀ φ : Test d, Cutoff φ → Weighted d ν C δ (P φ) J m := by
  have h : ∀ φ : Test d, ∃ p : ℝ, Cutoff φ → 1 ≤ p ∧
      ∀ (ν C δ : ℝ) (J : ℝ → ℕ) (m : ℝ → ℝ → ℕ), Chain d ν C δ J m →
        Weighted d ν C δ p J m := by
    intro φ
    by_cases hφ : Cutoff φ
    · obtain ⟨p, hp⟩ := constant_for φ hφ
      exact ⟨p, fun _ => hp⟩
    · exact ⟨1, fun h' => (hφ h').elim⟩
  choose P hP using h
  exact ⟨P, fun φ hφ => (hP φ hφ).1,
    fun ν C δ J m hc φ hφ => (hP φ hφ).2 ν C δ J m hc⟩

end Localization

/-- Lemma 3.1. -/
theorem lemma_3_1 (d : ℕ) (hd : 1 ≤ d) : Uniform d (Weighted d) := by
  obtain ⟨P, hP, hw⟩ := Localization.exists_constants d
  refine ⟨P, hP, ?_⟩
  intro ν hν
  obtain ⟨C, δ, J, m, hc⟩ := lemma_2_1 d hd ν hν
  exact ⟨C, δ, J, m, hc, hw ν C δ J m hc⟩

namespace ChainBridge

open Filter
open scoped Classical
set_option maxHeartbeats 3000000

variable {ν C δ P : ℝ} {J : ℝ → ℕ} {m : ℝ → ℝ → ℕ}

/-- Rescaling the frequency set keeps the physical index signed. -/
lemma porous_offsets {N : ℕ} {X Y : Set (Space d)} {A B : Finset ℕ}
    (hg : Good ν N X Y A B) {i : ℤ} {n s : ℕ} {j : ℕ → ℕ}
    (hj : Matches B i n s j) :
    PorousAt ((fun x : Space d => lengthAt i • x) '' Y) ν n (offsets i j) := by
  intro ℓ hℓ
  have hy : R493.LinePorous Y ν ((2 : ℝ) ^ (j ℓ)) :=
    hg.2.2.2.2.2.2 (j ℓ) (hj.2 ℓ hℓ)
  have heq : (2 : ℝ) ^ offsets i j ℓ = lengthAt i * (2 : ℝ) ^ (j ℓ) := by
    unfold offsets lengthAt
    rw [sub_eq_neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  rw [heq]
  exact R493.scaleLinePorous (lengthAt i) (by unfold lengthAt; positivity) hy

/-- Hole centers outside the selected family can be chosen arbitrarily. -/
lemma choose_centers {t : ℝ} (ht : 0 < t) {X : Set (Space d)} {G : Set (Lattice d)}
    (hh : HasHoles X ν t G) :
    ∃ z : Lattice d → Space d, ∀ k ∈ G,
      ball (t • z k) (2 * (ν / 4) * t) ⊆ ball (t • R493.latticePoint k) (t / 4) ∧
      Disjoint (ball (t • z k) (2 * (ν / 4) * t)) X := by
  let L := R493.dilationChange (d := d) t ht.ne'
  have h : ∀ k : Lattice d, ∃ w : Space d, k ∈ G →
      ball w (ν * t / 2) ⊆ ball (t • latticePoint k) (t / 4) ∧
      Disjoint (ball w (ν * t / 2)) X := by
    intro k
    by_cases hk : k ∈ G
    · obtain ⟨w, hw⟩ := hh k hk
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun hkg => (hk hkg).elim⟩
  choose w hw using h
  refine ⟨fun k => L.symm (w k), ?_⟩
  intro k hk
  have heq : t • L.symm (w k) = w k := L.apply_symm_apply _
  rw [heq, show 2 * (ν / 4) * t = ν * t / 2 by ring]
  exact hw k hk

/-- Cancel the positive Jacobian a and factor out the mass M. -/
lemma physical_factor {a M D V K b : ℝ} (ha : 0 < a) (hM : 0 < M)
    (h : K * (max (Real.sqrt (a * D) - b * Real.sqrt (a * M)) 0) ^ 2 ≤ a * V) :
    K * (max (Real.sqrt (D / M) - b) 0) ^ 2 * M ≤ V := by
  have ham := mul_pos ha hM
  have hDM : a * D = a * M * (D / M) := by field_simp <;> ring
  have heq : max (Real.sqrt (a * D) - b * Real.sqrt (a * M)) 0 =
      Real.sqrt (a * M) * max (Real.sqrt (D / M) - b) 0 := by
    rw [hDM, Real.sqrt_mul ham.le, mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),
      mul_zero, mul_sub, mul_comm b]
  rw [heq, mul_pow, Real.sq_sqrt ham.le] at h
  apply (mul_le_mul_iff_of_pos_left ha).mp
  calc
    _ = K * (a * M * (max (Real.sqrt (D / M) - b) 0) ^ 2) := by ring
    _ ≤ a * V := h

/-- The shifted cells can be any set of lattice indices. This version
    also takes any separated chain in the scaled frequency set. -/
lemma physical_step (hW : Weighted d ν C δ P J m)
    {r ε t : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) (he : ε ∈ Set.Ioo 0 1)
    (ht : 0 < t) {X Y : Set (Space d)} (hX : X.Nonempty)
    {v : ℕ → ℤ} (hv : Separated (J r) (m r ε) v)
    (hy : PorousAt ((fun x : Space d => t • x) '' Y) ν (J r) v)
    {f : Signal d} (hf : BandLimited f Y) (hne : f ≠ 0)
    (G : Set (Lattice d)) (z : Lattice d → Space d)
    (hh : ∀ k ∈ G, ball (t • z k) (2 * r * t) ⊆ ball (t • R493.latticePoint k) (t / 4) ∧
        Disjoint (ball (t • z k) (2 * r * t)) X) :
    let M := mass X t f Set.univ
    let θ := mass X t f ((fun x => t • x) '' (cells G)) / M
    mass X (t / 2) f Set.univ ≤
      (1 - r / (1 + 2 * r) * (P ^ 2)⁻¹ * Real.exp (-2 * C * cost d δ (J r) v) *
        (max (Real.sqrt θ - P * ε) 0) ^ 2) * M := by
  let A := R493.dilationChange (d := d) t ht.ne'
  let Z := A ⁻¹' X
  let S := (fun x : Space d => t • x) '' Y
  let g := R493.actualPullback A f
  let a := R493.actualJacobianFactor A
  let E := cost d δ (J r) v
  let M := R493.weightedMass X t f
  let D := ∫ x in R493.physicalCellUnion t G, R493.weightedDensity X t f x
  let V := ∫ x in R493.farFrom X r t, R493.weightedDensity X t f x
  have hM : 0 < M := R493.weightedMass_pos X ht f hne
  have hZ : Z.Nonempty := by
    obtain ⟨y, hyX⟩ := hX
    refine ⟨A.symm y, ?_⟩
    change A (A.symm y) ∈ X
    rwa [A.apply_symm_apply]
  have hgeom := R493.normalizedHoles t r ht hr.1 X hX G z hh
  have hballs : ∀ k ∈ G, ball (z k) r ⊆ cell k := by
    intro k hk
    rw [cell_eq]
    exact hgeom.1 k hk
  have hg : BandLimited g S := R493.dilation_freqSupport t ht f Y hf
  have hw : (P ^ 2)⁻¹ * Real.exp (-2 * C * E) *
      (max (Real.sqrt (mass Z 1 g (cells G)) - P * ε * Real.sqrt (mass Z 1 g Set.univ)) 0) ^ 2 ≤
      mass Z 1 g (holes G z r) :=
    (hW r hr ε he v hv S hy Z hZ G z hballs g hg).2.1
  rw [mass_univ_eq, cells_eq, holes_eq, mass_eq, mass_eq] at hw
  have hsub : (∫ x in R493.holeUnion G z r, R493.weightedDensity Z 1 g x) ≤
      ∫ x in R493.farFrom Z r 1, R493.weightedDensity Z 1 g x :=
    setIntegral_mono_set (R493.weightedDensity_integrable Z (by norm_num : 0 < (1 : ℝ)) g).restrict
      (Eventually.of_forall (R493.weightedDensity_nonneg Z (by norm_num : 0 < (1 : ℝ)) g))
      (Eventually.of_forall (fun _ hx => hgeom.2 hx))
  have hb := hw.trans hsub
  have hDscale := R493.scaled_setMass t ht X (R493.physicalCellUnion t G) hX
    (R493.physicalCellUnion_measurable t ht G) f
  change (∫ x in A ⁻¹' R493.physicalCellUnion t G, R493.weightedDensity Z 1 g x) = a * D at hDscale
  have heq : A ⁻¹' R493.physicalCellUnion t G = R493.cellUnion G :=
    R493.normalizedCellUnion_preimage t ht G
  rw [heq] at hDscale
  have hMscale : R493.weightedMass Z 1 g = a * M := R493.scaled_totalMass t ht X hX f
  have hVscale : (∫ x in R493.farFrom Z r 1, R493.weightedDensity Z 1 g x) = a * V :=
    R493.scaled_farMass t r ht X hX f
  rw [hDscale, hMscale, hVscale] at hb
  have hcost := physical_factor (R493.actualJacobianFactor_pos A) hM hb
  have hr' := hr.1
  have hfrac : 0 ≤ r / (1 + 2 * r) := by positivity
  have hdiff := (mul_le_mul_of_nonneg_left hcost hfrac).trans
    (R493.weightedMass_difference X ht hr'.le f)
  dsimp only
  rw [mass_univ_eq, mass_univ_eq, cells_eq, mass_eq]
  change R493.weightedMass X (t / 2) f ≤
    (1 - r / (1 + 2 * r) * (P ^ 2)⁻¹ * Real.exp (-2 * C * E) *
      (max (Real.sqrt (D / M) - P * ε) 0) ^ 2) * M
  change r / (1 + 2 * r) * ((P ^ 2)⁻¹ * Real.exp (-2 * C * E) *
      (max (Real.sqrt (D / M) - P * ε) 0) ^ 2 * M) ≤ M - R493.weightedMass X (t / 2) f at hdiff
  linarith only [hdiff]

end ChainBridge

section

variable {ν C δ P : ℝ} {J : ℝ → ℕ} {m : ℝ → ℝ → ℕ}

lemma partial_of_weighted (hν : ν ∈ Set.Ioo 0 (1 / 4)) (hP : 1 ≤ P)
    (hW : Weighted d ν C δ P J m) : Partial d ν C δ P J m := by
  simp only [Partial]
  intro ε he N X Y A B hg hX f hne hf i G hh j hj
  have ht : 0 < lengthAt i := by unfold lengthAt; positivity
  have hr : ν / 4 ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hν.1], by linarith [hν.2]⟩
  obtain ⟨z, hz⟩ := ChainBridge.choose_centers ht hh
  refine ⟨ChainBridge.physical_step hW hr he ht hX hj.1
    (ChainBridge.porous_offsets hg hj) hf hne G z hz, ?_⟩
  intro θ₀ hle hpos heps
  rw [max_comm]
  exact R493.paper_partial_uniform_factor _ θ₀ P ε hpos hle (by linarith) heps

end

namespace ChainBridge

open scoped Classical
set_option maxHeartbeats 3000000

/-- Starting at i, take the least admissible element each time.
    The value 0 for a failed search is never used on a matched chain. -/
def picks (B : Finset ℕ) (s i : ℕ) : ℕ → ℕ
  | 0 => i
  | ℓ + 1 => (R493.greedyNext B s (picks B s i ℓ)).getD 0

lemma picks_step {B : Finset ℕ} {s i ℓ w : ℕ}
    (hw : w ∈ B) (hle : picks B s i ℓ + s ≤ w) :
    IsLeast {n | n ∈ B ∧ picks B s i ℓ + s ≤ n} (picks B s i (ℓ + 1)) := by
  obtain ⟨k, hk, hkB, hkmin, _⟩ := R493.greedyNext_min B s (picks B s i ℓ) w hw hle
  rw [show picks B s i (ℓ + 1) = k by rw [picks, hk] <;> rfl]
  refine ⟨⟨hkB, hkmin⟩, ?_⟩
  intro v hv
  obtain ⟨k', hk', _, _, hkv⟩ := R493.greedyNext_min B s (picks B s i ℓ) v hv.1 hv.2
  have hkk : k = k' := Option.some.inj (hk.symm.trans hk')
  exact hkk.le.trans hkv

/-- A feasible chain is a coordinatewise upper bound for the greedy choices.
    No comparison of chains for distinct physical indices is required. -/
lemma picks_greedy {B : Finset ℕ} {i n s : ℕ} {j : ℕ → ℕ} (hn : 1 ≤ n)
    (hj : Matches B i n s j) : Greedy B i n s (picks B s i) := by
  have hstep : ∀ ℓ : ℕ, ℓ < n →
      IsLeast {w | w ∈ B ∧ picks B s i ℓ + s ≤ w} (picks B s i (ℓ + 1)) ∧
      picks B s i (ℓ + 1) ≤ j (ℓ + 1) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _
      have hB : j 1 ∈ B := hj.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
      have hs := hj.1.1
      unfold offsets at hs
      have hle : picks B s i 0 + s ≤ j 1 := by rw [picks]; omega
      have h := picks_step hB hle
      exact ⟨h, h.2 ⟨hB, hle⟩⟩
    | succ ℓ ih =>
      intro hℓ
      have hB : j (ℓ + 1 + 1) ∈ B :=
        hj.2 _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hs := hj.1.2 (ℓ + 1) (by omega) hℓ
      unfold offsets at hs
      have hprev := (ih (by omega)).2
      have hle : picks B s i (ℓ + 1) + s ≤ j (ℓ + 1 + 1) := by omega
      have h := picks_step hB hle
      exact ⟨h, h.2 ⟨hB, hle⟩⟩
  exact ⟨(hstep 0 hn).1, fun ℓ _ hℓ => (hstep ℓ hℓ).1⟩

lemma greedy_matches {B : Finset ℕ} {i n s : ℕ} {j : ℕ → ℕ} (hg : Greedy B i n s j) :
    Matches B i n s j := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h : i + s ≤ j 1 := hg.1.1.2
    unfold offsets
    omega
  · intro ℓ hℓ hℓn
    have h : j ℓ + s ≤ j (ℓ + 1) := (hg.2 ℓ hℓ hℓn).1.2
    unfold offsets
    omega
  · intro ℓ hℓ
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hℓ
    by_cases h : ℓ = 1
    · subst ℓ
      exact hg.1.1.1
    · have hh : j (ℓ - 1 + 1) ∈ B := (hg.2 (ℓ - 1) (by omega) (by omega)).1.1
      rwa [Nat.sub_add_cancel hlo] at hh

lemma matched_greedy {A B : Finset ℕ} {i n s : ℕ} (hn : 1 ≤ n)
    (hi : i ∈ matched A B n s) : i ∈ A ∧ Greedy B i n s (picks B s i) := by
  unfold matched at hi
  obtain ⟨hiA, j, hj⟩ := Finset.mem_filter.mp hi
  exact ⟨hiA, picks_greedy hn hj⟩

variable {ν C δ P : ℝ} {J : ℝ → ℕ} {m : ℝ → ℝ → ℕ}

/-- The porosity diameter at index i is half the physical length. -/
lemma all_holes {N : ℕ} {X Y : Set (Space d)} {A B : Finset ℕ}
    (hg : Good ν N X Y A B) {i : ℕ} (hi : i ∈ A) :
    HasHoles X ν (R493.dyadicLength i) Set.univ := by
  intro k _
  have hx := hg.2.2.2.2.2.1 i hi
  unfold lengthAt at hx
  rw [R493.dyadicPhysical] at hx
  obtain ⟨w, hw⟩ := hx (R493.dyadicLength i • latticePoint k)
  refine ⟨w, ?_⟩
  rw [show ν * R493.dyadicLength i / 2 = ν * (R493.dyadicLength i / 2) by ring,
    show R493.dyadicLength i / 4 = R493.dyadicLength i / 2 / 2 by ring]
  exact hw

/-- All cells give θ = 1. This step uses the same f at both lengths. -/
lemma contraction (hP : 1 ≤ P) (hp : Partial d ν C δ P J m)
    {N : ℕ} {X Y : Set (Space d)} {A B : Finset ℕ}
    (hg : Good ν N X Y A B) (hX : X.Nonempty)
    {f : Signal d} (hne : f ≠ 0) (hf : BandLimited f Y)
    {i : ℕ} (hi : i ∈ A) {j : ℕ → ℕ}
    (hj : Matches B i (J (ν / 4)) (m (ν / 4) (1 / (2 * P))) j) :
    R493.weightedMass X (R493.dyadicLength (i + 1)) f ≤
      (1 - kappa (ν / 4) P * Real.exp (-2 * C * cost d δ (J (ν / 4)) (offsets i j))) *
        R493.weightedMass X (R493.dyadicLength i) f := by
  have hP' : 0 < P := by linarith
  have he : 1 / (2 * P) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < 2 * P)).mpr ?_⟩
    linarith
  have hh : HasHoles X ν (lengthAt i) Set.univ := by
    unfold lengthAt
    rw [← R493.dyadicLength_int]
    exact all_holes hg hi
  have hb := (hp _ he N X Y A B hg hX f hne hf i Set.univ hh j hj).1
  have ht := R493.dyadicLength_pos i
  have hM := R493.weightedMass_pos X ht f hne
  have heq : (fun x : Space d => lengthAt i • x) '' (cells Set.univ) = Set.univ := by
    rw [cells_eq]
    unfold lengthAt
    rw [← R493.dyadicLength_int]
    exact R493.physicalCells_all _ ht
  have hpe : P * (1 / (2 * P)) = 1 / 2 := by field_simp <;> ring
  have hk : ν / 4 / (1 + 2 * (ν / 4)) * (P ^ 2)⁻¹ *
      Real.exp (-2 * C * cost d δ (J (ν / 4)) (offsets i j)) * (1 / 2) ^ 2 =
      kappa (ν / 4) P * Real.exp (-2 * C * cost d δ (J (ν / 4)) (offsets i j)) := by
    simp only [kappa, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq] at hb
  simp only [mass_univ_eq, lengthAt, ← R493.dyadicLength_int] at hb
  rw [div_self hM.ne', Real.sqrt_one, hpe,
    show max (1 - (1 / 2 : ℝ)) 0 = 1 / 2 by norm_num, hk] at hb
  rw [R493.dyadicLength_step]
  exact hb

/-- A null-measurable physical set suffices for the final restriction. -/
lemma norm_le_mass {X : Set (Space d)} (hX : NullMeasurableSet X volume)
    {t : ℝ} (ht : 0 < t) (f : Signal d) :
    localNorm f X ≤ Real.sqrt (R493.weightedMass X t f) := by
  unfold localNorm R493.weightedMass
  apply Real.sqrt_le_sqrt
  have he : (∫ x in X, ‖f x‖ ^ 2) = ∫ x in X, R493.weightedDensity X t f x := by
    apply setIntegral_congr_fun₀ hX
    intro x hx
    simp [R493.weightedDensity, R493.distanceWeight, Metric.infDist_zero_of_mem hx]
  rw [he]
  exact setIntegral_le_integral (R493.weightedDensity_integrable X ht f)
    (Filter.Eventually.of_forall (R493.weightedDensity_nonneg X ht f))

lemma exponential_bound (H : Finset ℕ) (κ : ℝ) (loss : ℕ → ℝ) :
    (∏ i ∈ H, Real.sqrt (1 - κ * loss i)) ≤
      Real.exp (-(κ / 2) * ∑ i ∈ H, loss i) := by
  calc
    _ ≤ ∏ i ∈ H, Real.exp (-(κ / 2) * loss i) := by
      apply Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _)
      intro i _
      have h : 1 - κ * loss i ≤ Real.exp (-(κ * loss i)) := by
        linarith only [Real.add_one_le_exp (-(κ * loss i))]
      apply Real.sqrt_le_iff.mpr
      refine ⟨Real.exp_nonneg _, ?_⟩
      rw [← Real.exp_nat_mul]
      convert h using 2 <;> ring
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

lemma kappa_bounds {r : ℝ} (hr : 0 < r) (hP : 1 ≤ P) :
    0 < kappa r P ∧ kappa r P < 1 := by
  have hP' : 0 < P := by linarith
  unfold kappa
  refine ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < (1 + 2 * r) * 4 * P ^ 2)).mpr ?_⟩
  have h1 : 1 ≤ 4 * P ^ 2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + 2 * r)
  nlinarith only [hr, h2]

end ChainBridge

section

open ChainBridge
open scoped Classical
set_option maxHeartbeats 3000000

variable {ν C δ P : ℝ} {J : ℝ → ℕ} {m : ℝ → ℝ → ℕ}

lemma survival_of_partial (hν : ν ∈ Set.Ioo 0 (1 / 4)) (hP : 1 ≤ P)
    (hChain : Chain d ν C δ J m) (hpart : Partial d ν C δ P J m) :
    Survival d ν C δ P J m := by
  simp only [Survival]
  intro N X Y A B hg
  let r := ν / 4
  let s := m r (1 / (2 * P))
  let H := matched A B (J r) s
  let j := picks B s
  let κ := kappa r P
  let E (i : ℕ) := cost d δ (J r) (offsets i (j i))
  let loss (i : ℕ) := Real.exp (-2 * C * E i)
  let γ (i : ℕ) := 1 - κ * loss i
  have hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨by unfold r; linarith [hν.1], by unfold r; linarith [hν.2]⟩
  have hn : 1 ≤ J r := (hChain.2.2 r hr).1.1.1
  have hgreedy : ∀ i ∈ H, i ∈ A ∧ Greedy B i (J r) s (j i) :=
    fun _ hi => matched_greedy hn hi
  refine ⟨j, fun i hi => (hgreedy i hi).2, ?_⟩
  intro f hf
  change localNorm f X ≤ (∏ i ∈ H, Real.sqrt (γ i)) * ‖f‖ ∧
    (∏ i ∈ H, Real.sqrt (γ i)) * ‖f‖ ≤ Real.exp (-(κ / 2) * ∑ i ∈ H, loss i) * ‖f‖
  refine ⟨?_, mul_le_mul_of_nonneg_right (exponential_bound H κ loss) (norm_nonneg f)⟩
  have hreg := norm_le_mass hg.2.1 (R493.dyadicLength_pos N) f
  by_cases hx : X.Nonempty
  swap
  · have hzero : localNorm f X = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hx]
      simp [localNorm]
    rw [hzero]
    exact mul_nonneg (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)) (norm_nonneg _)
  by_cases hz : f = 0
  · have h := hreg.trans (Real.sqrt_le_sqrt
      (R493.weightedMass_le_normSq X (R493.dyadicLength_pos N) f))
    rw [Real.sqrt_sq (norm_nonneg _)] at h
    simpa [hz] using h
  have hC : 0 < C := hChain.1
  have hδ : 0 < δ := hChain.2.1.1
  have hκ : 0 < κ ∧ κ < 1 := kappa_bounds hr.1 hP
  have hγ : ∀ i ∈ H, 0 ≤ γ i := by
    intro i _
    have hE : 0 ≤ E i := by
      unfold E cost
      apply Finset.sum_nonneg
      intro ℓ _
      unfold radius
      positivity
    have he : loss i ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : -2 * C ≤ 0) hE)
    exact sub_nonneg.mpr ((mul_le_of_le_one_right hκ.1.le he).trans hκ.2.le)
  let M (i : ℕ) := R493.weightedMass X (R493.dyadicLength i) f
  have hH : H ⊆ Finset.range N := fun i hi => hg.2.2.2.1 (hgreedy i hi).1
  have hm : ∀ i < N, M (i + 1) ≤ M i := by
    intro i _
    apply R493.weightedMass_mono X (R493.dyadicLength_pos (i + 1))
    rw [R493.dyadicLength_step]
    linarith [R493.dyadicLength_pos i]
  have hc : ∀ i ∈ H, M (i + 1) ≤ γ i * M i := by
    intro i hi
    exact contraction hP hpart hg hx hz hf (hgreedy i hi).1
      (greedy_matches (hgreedy i hi).2)
  have hbound := R493.finite_variable_survival M γ H N hH hγ hc hm
  have hprod : 0 ≤ ∏ i ∈ H, γ i := Finset.prod_nonneg hγ
  have hstart := R493.weightedMass_le_normSq X (R493.dyadicLength_pos 0) f
  have hfinish := hreg.trans (Real.sqrt_le_sqrt
    (hbound.trans (mul_le_mul_of_nonneg_left hstart hprod)))
  rw [Real.sqrt_mul hprod, Real.sqrt_sq (norm_nonneg _), R493.survival_half_prod γ H hγ] at hfinish
  exact hfinish

end

/-- Proposition 4.1 with the choices made in Lemmas 2.1 and 3.1. -/
theorem proposition_4_1 (d : ℕ) (hd : 1 ≤ d) :
    Uniform d (fun ν C δ P J m => Weighted d ν C δ P J m ∧ Survival d ν C δ P J m) := by
  obtain ⟨P, hP, hw⟩ := lemma_3_1 d hd
  refine ⟨P, hP, ?_⟩
  intro ν hν
  obtain ⟨C, δ, J, m, hchain, hweight⟩ := hw ν hν
  refine ⟨C, δ, J, m, hchain, ?_⟩
  intro φ hφ
  have hh := hweight φ hφ
  exact ⟨hh, survival_of_partial hν (hP φ hφ) hchain (partial_of_weighted hν (hP φ hφ) hh)⟩

/-- Proposition 4.2, including the uniform positive-part lower bound. -/
theorem proposition_4_2 (d : ℕ) (hd : 1 ≤ d) :
    Uniform d (fun ν C δ P J m => Weighted d ν C δ P J m ∧ Partial d ν C δ P J m) := by
  obtain ⟨P, hP, hw⟩ := lemma_3_1 d hd
  refine ⟨P, hP, ?_⟩
  intro ν hν
  obtain ⟨C, δ, J, m, hchain, hweight⟩ := hw ν hν
  refine ⟨C, δ, J, m, hchain, ?_⟩
  intro φ hφ
  have hh := hweight φ hφ
  exact ⟨hh, partial_of_weighted hν (hP φ hφ) hh⟩

/-- Lemma 5.1. K can be any positive product Jm. The bound uses signed subtraction. -/
theorem lemma_5_1 (N J m L : ℕ) (hN : 1 ≤ N) (hJ : 1 ≤ J) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (A B : Finset ℕ) (hA : A ⊆ Finset.range N) (hB : B ⊆ Finset.range N) :
    (A.card : ℤ) + B.card - N - ((J * m : ℕ) : ℤ) * ⌈(N : ℝ) / L⌉ ≤
      (windowCount A B (J * m) L : ℤ) := by
  have hinter (i : ℕ) : R493.laterInWindow B i L = B ∩ Finset.Ioc i (i + L) := by
    ext j
    simp only [R493.laterInWindow, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ioc]
  have hcount : (R493.enoughInWindow A B (J * m) L).card = windowCount A B (J * m) L := by
    unfold windowCount
    apply congrArg Finset.card
    ext i
    simp only [R493.enoughInWindow, Finset.mem_filter, hinter]
  let q := (N - 1) / L
  have hqL : q * L < N :=
    lt_of_le_of_lt (Nat.div_mul_le_self (N - 1) L) (by omega)
  have hq : (q : ℤ) < ⌈(N : ℝ) / L⌉ := by
    apply Int.lt_ceil.mpr
    apply (lt_div_iff₀ (show 0 < (L : ℝ) by exact_mod_cast (show 0 < L from hL))).mpr
    exact_mod_cast hqL
  have hbound := R493.finiteWindow_count A B N (J * m) L hN hL hA hB
  rw [hcount] at hbound
  have hcast : (A.card : ℤ) + B.card ≤ N + ((J * m : ℕ) : ℤ) * ((q : ℤ) + 1) +
      (windowCount A B (J * m) L : ℤ) := by
    change A.card + B.card ≤ N + J * m * (q + 1) + windowCount A B (J * m) L at hbound
    exact_mod_cast hbound
  have hqs : (q : ℤ) + 1 ≤ ⌈(N : ℝ) / L⌉ := by omega
  have hmul := mul_le_mul_of_nonneg_left hqs
    (show 0 ≤ ((J * m : ℕ) : ℤ) by positivity)
  linarith only [hcast, hmul]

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
  obtain ⟨P, hP, hweighted⟩ := Localization.exists_constants d
  refine ⟨Localization.cutoff_exists d, P, hP, ?_⟩
  intro ν hν
  obtain ⟨c, C, H, δ, J, m, hsingle, hchain⟩ := bf_chain d hd ν hν
  refine ⟨c, C, H, δ, J, m, hsingle, hchain, ?_⟩
  intro φ hφ
  have hw := hweighted ν C δ J m hchain φ hφ
  have hp := partial_of_weighted hν (hP φ hφ) hw
  exact ⟨hw, survival_of_partial hν (hP φ hφ) hchain hp, hp⟩

end PalomarR493
