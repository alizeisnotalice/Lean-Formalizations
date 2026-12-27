module

public import Mathlib

/-!
# Simple interpolation in polydisc Hardy spaces

Independent comparison statements for Hexagon 2612.08010v1. All integrals
and sums defining powers of norms use extended nonnegative reals.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate Classical

namespace PTZ.R466

/-- One angular coordinate, measured in turns. -/
abbrev Angle := AddCircle (1 : ℝ)

/-- Ambient complex coordinates. Only the open polydisc is used for function values. -/
abbrev Point (d : ℕ) := Fin d → ℂ

/-- Distinguished boundary in angular coordinates. -/
abbrev Boundary (d : ℕ) := Fin d → Angle

/-- Product of normalized Haar measures on the angular circles. -/
def boundaryMeasure (d : ℕ) : Measure (Boundary d) :=
  Measure.pi (fun _ : Fin d => @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)

/-- Open polydisc. -/
def polydisc (d : ℕ) : Set (Point d) := {z | ∀ j, ‖z j‖ < 1}

/-- Product planar area restricted to the polydisc, normalized in each coordinate. -/
def area (d : ℕ) : Measure (Point d) :=
  Measure.pi (fun _ : Fin d =>
    ENNReal.ofReal (1 / Real.pi) • (volume : Measure ℂ).restrict {w | ‖w‖ < 1})

variable {d : ℕ} {ι : Type*}

/-- Finite or countable distinct nodes when the index type is countable. -/
def nodes (z : ι → Point d) : Prop :=
  Function.Injective z ∧ ∀ i, z i ∈ polydisc d

/-- Boundary point at the given angle. -/
def phase (θ : Angle) : ℂ := (AddCircle.toCircle θ : ℂ)

/-- Analyticity on the polydisc. -/
def holomorphic (f : Point d → ℂ) : Prop := DifferentiableOn ℂ f (polydisc d)

/-- Separate harmonicity on each complex coordinate disc. -/
def separatelyHarmonic (f : Point d → ℂ) : Prop :=
  ∀ z ∈ polydisc d, ∀ j : Fin d,
    InnerProductSpace.HarmonicOnNhd (fun w : ℂ => f (Function.update z j w))
      {w : ℂ | ‖w‖ < 1}

/-- The s-th power of a complex modulus as an extended nonnegative real. -/
def power (s : ℝ) (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖w‖ ^ s)

/-- Radial Hardy norm or quasi-norm raised to s. -/
def hardy (s : ℝ) (f : Point d → ℂ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (_ : r < 1),
    ∫⁻ θ, power s (f (fun j => (r : ℂ) * phase (θ j))) ∂boundaryMeasure d

/-- Interior Bergman norm or quasi-norm raised to s. -/
def bergman (s : ℝ) (f : Point d → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, power s (f z) ∂area d

/-- Hardy node weight. -/
def a (z : Point d) : ℝ := ∏ j, (1 - ‖z j‖ ^ 2)

/-- Bergman node weight. -/
def b (z : Point d) : ℝ := ∏ j, (1 - ‖z j‖ ^ 2) ^ 2

/-- The actual Szegő kernel on the distinguished boundary. -/
def szego (z : Point d) (θ : Boundary d) : ℂ :=
  ∏ j, (1 - conj (z j) * phase (θ j))⁻¹

/-- Normalized trace with the indicated node weight. -/
def trace (W : Point d → ℝ) (z : ι → Point d) (p : ℝ) (f : Point d → ℂ) (i : ι) : ℂ :=
  ((W (z i) ^ (1 / p) : ℝ) : ℂ) * f (z i)

/-- Sequence norm raised to p, infinite when the data are outside ℓᵖ. -/
def sequencePower (p : ℝ) (v : ι → ℂ) : ℝ≥0∞ := ∑' i, power p (v i)

/-- Simple interpolation prescribes arbitrary ℓᵖ data without a bound on all traces. -/
def simple (M : ℝ → (Point d → ℂ) → ℝ≥0∞) (W : Point d → ℝ) (z : ι → Point d)
    (p : ℝ) : Prop :=
  ∀ v : ι → ℂ, sequencePower p v < ⊤ →
    ∃ f, holomorphic f ∧ M p f < ⊤ ∧ trace W z p f = v

/-- Uniform cost of choosing one interpolant for each datum, with no linear choice. -/
def interpolationCost (M : ℝ → (Point d → ℂ) → ℝ≥0∞) (W : Point d → ℝ)
    (z : ι → Point d) (p C : ℝ) : Prop :=
  ∀ v : ι → ℂ, sequencePower p v < ⊤ →
    ∃ f, holomorphic f ∧ M p f < ⊤ ∧ trace W z p f = v ∧
      (M p f).toReal ^ (1 / p) ≤ C * (sequencePower p v).toReal ^ (1 / p)

/-- A bounded normalized trace on the entire analytic space that is also onto. -/
def universal (M : ℝ → (Point d → ℂ) → ℝ≥0∞) (W : Point d → ℝ)
    (z : ι → Point d) (p : ℝ) : Prop :=
  simple M W z p ∧ ∃ C : ℝ, 0 < C ∧
    ∀ f, holomorphic f → M p f < ⊤ →
      sequencePower p (trace W z p f) ≤ ENNReal.ofReal (C ^ p) * M p f

/-- Atomic Carleson inequality at exponent s, with a constant on the s-th powers. -/
def embeds (P : (Point d → ℂ) → Prop) (M : ℝ → (Point d → ℂ) → ℝ≥0∞)
    (W : Point d → ℝ) (z : ι → Point d) (s C : ℝ) : Prop :=
  ∀ f, P f → M s f < ⊤ →
    (∑' i, ENNReal.ofReal (W (z i)) * power s (f (z i))) ≤ ENNReal.ofReal C * M s f

/-- An arc is either the entire circle or a positive-length proper interval modulo one.
The endpoints of the interval may independently be present or absent. -/
def arc (I : Set Angle) (l : ℝ) : Prop :=
  (I = univ ∧ l = 1) ∨
  (0 < l ∧ l < 1 ∧ ∃ t : ℝ,
    ((fun x : ℝ => (x : Angle)) '' Ioo t (t + l)) ⊆ I ∧
    I ⊆ ((fun x : ℝ => (x : Angle)) '' Icc t (t + l)))

/-- The origin belongs only to the full-circle tent. -/
def arcTent (I : Set Angle) (l : ℝ) (w : ℂ) : Prop :=
  (I = univ ∧ ‖w‖ < 1) ∨
  (∃ θ ∈ I, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - r ≤ l ∧ w = (r : ℂ) * phase θ)

/-- Union over all product rectangles contained in U. -/
def tent (U : Set (Boundary d)) (w : Point d) : Prop :=
  ∃ (I : Fin d → Set Angle) (l : Fin d → ℝ),
    (∀ j, arc (I j) (l j)) ∧ (∀ θ : Boundary d, (∀ j, θ j ∈ I j) → θ ∈ U) ∧
    ∀ j, arcTent (I j) (l j) (w j)

/-- Product Carleson test on all open subsets of the distinguished boundary. -/
def openSetBound (z : ι → Point d) (C : ℝ) : Prop :=
  ∀ U : Set (Boundary d), IsOpen U →
    (∑' i, if tent U (z i) then ENNReal.ofReal (a (z i)) else 0) ≤
      ENNReal.ofReal C * boundaryMeasure d U

/-- The three embedding and packing assertions. Only the harmonic constant varies with s. -/
def hardyBounds (z : ι → Point d) (C₀ A : ℝ) (H : ℝ → ℝ) : Prop :=
  0 < C₀ ∧ 0 < A ∧ openSetBound z C₀ ∧
  (∀ s : ℝ, 0 < s → embeds holomorphic hardy a z s A) ∧
  (∀ s : ℝ, 1 < s → 0 < H s ∧ embeds separatelyHarmonic hardy a z s (H s))

/-- Theorem 1.1. Simple interpolation implies the full open-set and embedding bounds
and universal interpolation. The second clause makes the constant dependence explicit. -/
theorem theorem_1_1 [Countable ι] (hd : 1 ≤ d) (p : ℝ) (hp : 2 < p)
    (z : ι → Point d) (hz : nodes z) (hs : simple hardy a z p) :
    ((∃ C₀ A H, hardyBounds z C₀ A H) ∧ universal hardy a z p) ∧
    (∀ C : ℝ, 0 < C → ∃ C₀ A H, ∀ (κ : Type) [Countable κ] (w : κ → Point d),
      nodes w → interpolationCost hardy a w p C → hardyBounds w C₀ A H) := by
  sorry

/-- Lemma 2.1. The same constant controls interpolation and lower synthesis. -/
theorem lemma_2_1 [Countable ι] (hd : 1 ≤ d) (p : ℝ) (hp : 1 < p)
    (z : ι → Point d) (hz : nodes z) (hs : simple hardy a z p) :
    ∃ C : ℝ, 0 < C ∧ interpolationCost hardy a z p C ∧
      ∀ (J : Finset ι) (c : ι → ℂ),
        let q := p / (p - 1)
        C⁻¹ * (∑ i ∈ J, ‖c i‖ ^ q) ^ (1 / q) ≤
          (∫⁻ θ, power q (∑ i ∈ J, c i * ((a (z i) ^ (1 / p) : ℝ) : ℂ) *
            szego (z i) θ) ∂boundaryMeasure d).toReal ^ (1 / q) := by
  sorry

/-- Uniform average over all independent signs indexed by a finite set. -/
def signMean (J : Finset ι) (g : (↥J → Bool) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ ε : ↥J → Bool, g ε) / (2 : ℝ≥0∞) ^ J.card

/-- A Boolean sign realized in the complex numbers. -/
def sign (u : Bool) : ℂ := if u then 1 else -1

/-- Explicit localization threshold, with β equal to 1 − q/2. -/
def eta (q : ℝ) (c A₀ : ℝ≥0) : ℝ :=
  ((c : ℝ) * (A₀ : ℝ) ^ (-q / 2)) ^ (1 / (1 - q / 2))

/-- Lemma 3.1. General localization on a measure space with the exact packing constant. -/
theorem lemma_3_1 {X : Type*} [MeasurableSpace X] (m : Measure X)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (v : ι → X → ℂ) (hv : ∀ i, Measurable (v i))
    (R : ι → Set X) (q : ℝ) (hq : 1 < q) (hq' : q < 2) (c A₀ M₀ δ : ℝ≥0)
    (hsign : ∀ J : Finset ι,
      ENNReal.ofReal ((c : ℝ) * ∑ i ∈ J, w i) ≤
        signMean J (fun ε => ∫⁻ x, power q (∑ i : ↥J, sign (ε i) * v i.val x) ∂m))
    (hint : ∀ i, (∫⁻ x, power q (v i x) ∂m) ≤ ENNReal.ofReal ((A₀ : ℝ) * w i))
    (hmax : ∀ i x, ‖v i x‖ ^ q ≤ (M₀ : ℝ))
    (htail : ∀ i, (∫⁻ x in (R i)ᶜ, power q (v i x) ∂m) ≤ ENNReal.ofReal ((δ : ℝ) * w i))
    (hδ : (δ : ℝ) < eta q c A₀) :
    ∀ J : Finset ι, ENNReal.ofReal (∑ i ∈ J, w i) ≤
      ENNReal.ofReal ((M₀ : ℝ) / (eta q c A₀ - (δ : ℝ))) * m (⋃ i ∈ J, R i) := by
  sorry

/-- Least Hardy norm for unweighted sign data on J, free off J. -/
def signCost (z : ι → Point d) (p : ℝ) (J : Finset ι) (ε : ↥J → Bool) : ℝ≥0∞ :=
  ⨅ (f : Point d → ℂ) (_ : holomorphic f) (_ : hardy p f < ⊤)
    (_ : ∀ i : ↥J, f (z i.val) = sign (ε i)), (hardy p f) ^ (1 / p)

/-- Total Hardy weight of a finite family. -/
def mass (z : ι → Point d) (J : Finset ι) : ℝ := ∑ i ∈ J, a (z i)

/-- A positive fraction of all sign assignments have uniformly bounded relative cost. -/
def fractionTest (z : ι → Point d) (p : ℝ) : Prop :=
  ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧ ∀ J : Finset ι, J.Nonempty →
    ENNReal.ofReal τ ≤ signMean J (fun ε =>
      if signCost z p J ε ≤ ENNReal.ofReal (C * mass z J ^ (1 / p)) then 1 else 0)

/-- A uniform positive moment bound for the finite sign interpolation cost. -/
def momentTest (z : ι → Point d) (p : ℝ) : Prop :=
  ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ J : Finset ι, J.Nonempty →
    signMean J (fun ε => signCost z p J ε ^ t) ≤
      ENNReal.ofReal (C ^ t * mass z J ^ (t / p))

/-- Proposition 5.1. Either test suffices for the geometric and embedding conclusions. -/
theorem proposition_5_1 [Countable ι] (hd : 1 ≤ d) (p : ℝ) (hp : 2 < p)
    (z : ι → Point d) (hz : nodes z) (ht : fractionTest z p ∨ momentTest z p) :
    ∃ C₀ A H, hardyBounds z C₀ A H := by
  sorry

/-- The Chalmoukis–Dayan property cited in Remark 5.2. -/
def priorExample (z : ι → Point d) : Prop :=
  nodes z ∧ (∀ t : ℝ, 1 ≤ t → t ≤ 2 → simple hardy a z t) ∧
    (∀ t : ℝ, 1 ≤ t → ¬ ∃ C : ℝ, 0 < C ∧ embeds holomorphic hardy a z t C)

/-- Remark 5.2. Power reduction on the cited example, with its construction left to the citation. -/
theorem remark_5_2 [Countable ι] (hd : 2 ≤ d) (z : ι → Point d) (hz : priorExample z)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    simple hardy a z p ∧ ¬ (∃ C : ℝ, 0 < C ∧ embeds holomorphic hardy a z p C) := by
  sorry

/-- Remark 5.2. The threshold for every d ≥ 2. The paper credits the negative
construction to Chalmoukis and Dayan, Theorem 1.1. -/
theorem remark_5_2_threshold (hd : 2 ≤ d) (p : ℝ) (hp : 0 < p) :
    (∀ (κ : Type) [Countable κ] (w : κ → Point d), nodes w →
      simple hardy a w p → universal hardy a w p) ↔ 2 < p := by
  sorry

/-- Proposition 6.1. Product area embeddings and universality at the original exponent. -/
theorem proposition_6_1 [Countable ι] (hd : 1 ≤ d) (p : ℝ) (hp : 2 < p)
    (z : ι → Point d) (hz : nodes z) (hs : simple bergman b z p) :
    (∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ embeds holomorphic bergman b z s C) ∧
    universal bergman b z p := by
  sorry

end PTZ.R466
