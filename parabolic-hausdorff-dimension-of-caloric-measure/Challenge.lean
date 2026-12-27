module

public import Mathlib

@[expose] public section

namespace PalomarQ22
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction ContDiff Classical Gradient RealInnerProductSpace
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Time := Metric.Snowflaking ℝ (1/2:ℝ) (by norm_num) (by norm_num)
-- Fix the identical Borel instances even when the proof imports a
-- definitionally equal instance for the original parabolic time.
local instance (priority := 10000) instMeasurableSpaceTime : MeasurableSpace Time := borel Time
local instance (priority := 10000) instBorelSpaceTime : BorelSpace Time := ⟨rfl⟩
abbrev ST (n : ℕ) := Space n × Time
abbrev Ordinary (n : ℕ) := Space n × ℝ
abbrev Paths (n : ℕ) := C(ℝ≥0, Space n)

def embed {n : ℕ} (z : Ordinary n) : ST n := (z.1, ⟨z.2⟩)
def reflectTime {n : ℕ} (z : ST n) : ST n := (z.1, ⟨-z.2.val⟩)
def coordPath {n : ℕ} (i : Fin n) (p : Paths n) : C(ℝ≥0, ℝ) :=
  ⟨fun t => p t i, by fun_prop⟩

/-- The Wiener probability is uniquely specified by its coordinate Brownian processes
and independence of the full coordinate paths, not by any exit or dimension result. -/
def standardWiener {n : ℕ} (P : Measure (Paths n)) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ i : Fin n, IsBrownianReal (fun t p => p t i) P) ∧
  iIndepFun (fun i : Fin n => coordPath i) P

def canonicalWiener (n : ℕ) : Measure (Paths n) :=
  if h : ∃ P, standardWiener (n:=n) P then h.choose else 0

inductive Orientation where | past | future deriving DecidableEq

def movingPoint {n : ℕ} (c : Orientation) (z : ST n) (p : Paths n) (t : ℝ≥0) : ST n :=
  (z.1 + Real.sqrt 2 • p t, ⟨match c with
    | .past => z.2.val - (t:ℝ)
    | .future => z.2.val + (t:ℝ)⟩)

def firstOutside {n : ℕ} (c : Orientation) (D : Set (ST n)) (z : ST n) (p : Paths n) : ℝ≥0∞ :=
  ⨅ t : ℝ≥0, ⨅ (_ : movingPoint c z p t ∉ D), (t : ℝ≥0∞)

def physicalExit {n : ℕ} (c : Orientation) (D : Set (ST n)) (z : ST n) : Measure (ST n) :=
  Measure.map (fun p => movingPoint c z p ((firstOutside c D z p).toNNReal))
    ((canonicalWiener n).restrict {p | firstOutside c D z p < (∞ : ℝ≥0∞)})

def upperDim {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) : ℝ≥0∞ :=
  sInf {s | ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ = 0 ∧ s = dimH E}

def lowerDim {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) : ℝ≥0∞ :=
  sInf {s | ∃ E : Set X, MeasurableSet E ∧ 0 < μ E ∧ s = dimH E}

def caloricDimension (n : ℕ) (c : Orientation) : ℝ≥0∞ :=
  sSup {s | ∃ D : Set (ST n), IsOpen D ∧ ∃ z ∈ D,
    physicalExit c D z ≠ 0 ∧ s = upperDim (physicalExit c D z)}

def packAt {X : Type*} [MetricSpace X] (s δ : ℝ≥0) (E : Set X) : ℝ≥0∞ :=
  sSup {v | ∃ A : Finset X, ∃ r : X → ℝ≥0,
    (↑A : Set X) ⊆ E ∧ (∀ x ∈ A, 0 < r x ∧ r x ≤ δ) ∧
    (↑A : Set X).PairwiseDisjoint (fun x => Metric.ball x (r x : ℝ)) ∧
    v = ∑ x ∈ A, (↑(2*r x):ℝ≥0∞)^(s:ℝ)}

def packPre {X : Type*} [MetricSpace X] (s : ℝ≥0) (E : Set X) : ℝ≥0∞ :=
  ⨅ δ : {δ : ℝ≥0 // 0 < δ}, packAt s δ E

def packOuter {X : Type*} [MetricSpace X] (s : ℝ≥0) (E : Set X) : ℝ≥0∞ :=
  ⨅ A : {A : ℕ → Set X // E ⊆ ⋃ j, A j}, ∑' j, packPre s (A.1 j)

def packingDim {X : Type*} [MetricSpace X] (E : Set X) : ℝ≥0∞ :=
  sInf {v | ∃ s : ℝ≥0, packOuter s E = 0 ∧ v = ↑s}

/-- Essential backward boundary; normal points see the past exterior arbitrarily
nearby, and semisingular points see strictly future interior arbitrarily nearby. -/
def normalBoundary {n : ℕ} (D : Set (ST n)) : Set (ST n) :=
  {e ∈ frontier D | ∀ r > 0, ∃ w ∉ D, w.2.val < e.2.val ∧ dist w e < r}

def essential {n : ℕ} (D : Set (ST n)) : Set (ST n) :=
  normalBoundary D ∪ ((frontier D\normalBoundary D) ∩
    {e | ∀ r > 0, ∃ w ∈ D, e.2.val < w.2.val ∧ dist w e < r})

def approach {n : ℕ} (D : Set (ST n)) (e : ST n) : Set (ST n) :=
  if e ∈ normalBoundary D then D else D ∩ {z | e.2.val < z.2.val}

def cylinder {n : ℕ} (x : Space n) (r a b : ℝ) : Set (Ordinary n) :=
  Metric.ball x r ×ˢ Ioo a b

def closedCylinder {n : ℕ} (x : Space n) (r a b : ℝ) : Set (Ordinary n) :=
  Metric.closedBall x r ×ˢ Icc a b

def parabolicBoundary {n : ℕ} (x : Space n) (r a b : ℝ) : Set (Ordinary n) :=
  (Metric.closedBall x r ×ˢ {a}) ∪ (Metric.sphere x r ×ˢ Icc a b)

def timePartial {n : ℕ} (h : Ordinary n → ℝ) (z : Ordinary n) : ℝ :=
  deriv (fun t => h (z.1,t)) z.2

def coordSecond {n : ℕ} (h : Ordinary n → ℝ) (z : Ordinary n) (i : Fin n) : ℝ :=
  deriv (deriv (fun t : ℝ => h (z.1 + t • EuclideanSpace.single i (1:ℝ), z.2))) 0

-- Fix the same real multiplication instance in both independent statements.
set_option backward.isDefEq.respectTransparency true in
attribute [local instance 10000] Real.instMul in
def classicalHeat {n : ℕ} (U : Set (Ordinary n)) (h : Ordinary n → ℝ) : Prop :=
  ContinuousOn h U ∧
  (∀ t, ContDiffOn ℝ 2 (fun x : Space n => h (x,t)) {x | (x,t) ∈ U}) ∧
  (∀ x : Space n, ContDiffOn ℝ 1 (fun t => h (x,t)) {t | (x,t) ∈ U}) ∧
  ContinuousOn (fun z => fderiv ℝ (fun x : Space n => h (x,z.2)) z.1) U ∧
  ContinuousOn (fun z => fderiv ℝ (fun x : Space n => fderiv ℝ (fun y : Space n => h (y,z.2)) x) z.1) U ∧
  ContinuousOn (timePartial h) U ∧
  ∀ z∈U, (∑ i : Fin n, coordSecond h z i) - timePartial h z = 0

def supertemperature {n : ℕ} (D : Set (ST n)) (v : ST n → EReal) : Prop :=
  LowerSemicontinuousOn v D ∧
  ∀ (x : Space n) (r a b : ℝ), 0 < r → a < b → embed '' closedCylinder x r a b ⊆ D →
    ∀ h : Ordinary n → ℝ, ContinuousOn h (closedCylinder x r a b) →
      classicalHeat (cylinder x r a b) h →
      (∀ z ∈ parabolicBoundary x r a b, (h z : EReal) ≤ v (embed z)) →
      ∀ z ∈ cylinder x r a b, (h z : EReal) ≤ v (embed z)

def heatPolar {n : ℕ} (F : Set (ST n)) : Prop :=
  ∃ v : ST n → EReal, supertemperature univ v ∧ (∀ z, 0 ≤ v z) ∧
    Dense {z | v z ≠ ⊤} ∧ ∀ z ∈ F, v z = ⊤

def admissibleUpper {n : ℕ} (D : Set (ST n)) (f : essential D → ℝ) (v : ST n → EReal) : Prop :=
  supertemperature D v ∧ (∃ a : ℝ, ∀ z∈D, (a:EReal)≤ v z) ∧
    ∀ e : essential D, ∀ ε > 0,
      ∀ᶠ z in 𝓝[approach D e.val] e.val, ((f e - ε : ℝ):EReal) ≤ v z

def upperPerron {n : ℕ} (D : Set (ST n)) (f : essential D → ℝ) (z : ST n) : EReal :=
  sInf {v | ∃ h, admissibleUpper D f h ∧ v = h z}

def lowerPerron {n : ℕ} (D : Set (ST n)) (f : essential D → ℝ) (z : ST n) : EReal :=
  -upperPerron D (fun e => -f e) z

def regularAt {n : ℕ} (D : Set (ST n)) (e : essential D) : Prop :=
  ∀ f : essential D →ᵇ ℝ,
    Tendsto (upperPerron D f) (𝓝[approach D e.val] e.val) (𝓝 (f e:EReal)) ∧
    Tendsto (lowerPerron D f) (𝓝[approach D e.val] e.val) (𝓝 (f e:EReal))

def representsPerron {n : ℕ} (D : Set (ST n)) (z : ST n) (μ : Measure (essential D)) : Prop :=
  IsFiniteMeasure μ ∧ ∀ f : essential D →ᵇ ℝ,
    upperPerron D f z = ((∫ e, f e ∂μ):ℝ) ∧
    lowerPerron D f z = ((∫ e, f e ∂μ):ℝ)

def analyticCaloricDim (n : ℕ) : ℝ≥0∞ :=
  sSup {s | ∃ D : Set (ST n), IsOpen D ∧ IsConnected D ∧ ∃ z∈D,
    (∃ F, heatPolar F ∧ ∀ e : essential D, e.val ∉ F → regularAt D e) ∧
    ∃ μ : Measure (essential D), representsPerron D z μ ∧ s = upperDim (Measure.map Subtype.val μ)}

def caloricGap (n : ℕ) : ℝ := n+2-(analyticCaloricDim n).toReal

def harmonicExit {n : ℕ} (D : Set (Space n)) (x : Space n) : Measure (Space n) :=
  Measure.map Prod.fst (physicalExit .future (Prod.fst ⁻¹' D) (x,⟨0⟩))

def harmonicDim (n : ℕ) : ℝ≥0∞ :=
  sSup {s | ∃ D : Set (Space n), IsOpen D ∧ ∃ x∈D,
    harmonicExit D x ≠ 0 ∧ s = upperDim (harmonicExit D x)}
def harmonicGap (n : ℕ) : ℝ := n-(harmonicDim n).toReal

/-- Independently specified Brownian law, existence and uniqueness. -/
theorem actual_wiener_spec (n : ℕ) : ∃! P : Measure (Paths n), standardWiener P := by sorry

/-- Theorem 1, both clocks and actual bounded exit witness. -/
theorem theorem_1 (n : ℕ) (hn : 1 ≤ n) (c : Orientation) :
    ENNReal.ofReal ((n:ℝ)+1+1/4170) < caloricDimension n c ∧
    caloricDimension n c ≤ (n:ℝ≥0∞)+4/3 ∧
    ∃ D : Set (ST n), ∃ z∈D, IsOpen D ∧ IsConnected D ∧
      (∀ᵐ p ∂canonicalWiener n, firstOutside c D z p ≤ 7) ∧
      ENNReal.ofReal ((n:ℝ)+1+1/4170) < upperDim (physicalExit c D z) := by sorry

/-- Theorem 2 with the actual analytic essential boundary representation, not only a stochastic proxy. -/
theorem theorem_2 (n : ℕ) (hn : 1 ≤ n) :
    ∃ D F : Set (ST n), IsOpen D ∧ IsConnected D ∧
      (0,⟨0⟩) ∈ D ∧ D ⊆ {z | (∀ i, |z.1 i|<1) ∧ |z.2.val|<1} ∧
      reflectTime '' D=D ∧ MeasurableSet F ∧ F⊆frontier D ∧
      dimH F ≤ ENNReal.ofReal ((n:ℝ)-1+1/33) ∧ heatPolar F ∧
      (∀ c z, z ∈ D → (∀ p : Paths n, firstOutside c D z p ≤ 2) ∧
        ENNReal.ofReal ((n:ℝ)+1+1/26000)< lowerDim (physicalExit c D z) ∧ physicalExit c D z F=0) ∧
      (∀ z∈D, ∃ μ : Measure (essential D), representsPerron D z μ ∧
        Measure.map Subtype.val μ=physicalExit .past D z ∧
        ∀ ν : Measure (essential D), representsPerron D z ν → ν=μ) ∧
      (∀ z∈D, ∃ μ : Measure (essential (reflectTime '' D)),
        representsPerron (reflectTime '' D) (reflectTime z) μ ∧
        Measure.map (fun e => reflectTime e.val) μ=physicalExit .future D z ∧
        ∀ ν : Measure (essential (reflectTime '' D)),
          representsPerron (reflectTime '' D) (reflectTime z) ν → ν=μ) ∧
      (∀ e : essential D, e.val∉F → regularAt D e) ∧
      (∀ e : essential (reflectTime '' D), reflectTime e.val∉F → regularAt (reflectTime '' D) e) := by sorry

/-- The printed strict elliptic/caloric gap corollary, both listed dimensions. -/
theorem corollary_gap : ∀ n : ℕ, n=1 ∨ n=2 →
    caloricGap n < 1-1/26000 ∧ (1-1/26000 : ℝ)< harmonicGap n ∧ harmonicGap n=1 := by sorry

/-- Theorem 3, every positive Borel carrier has full genuine packing dimension. -/
theorem theorem_3 (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : Set (ST n), ∃ z∈D, IsOpen D ∧ IsConnected D ∧
      (∀ᵐ p ∂canonicalWiener n, firstOutside .future D z p<1) ∧
      upperDim (physicalExit .future D z)=n ∧
      ∀ E, MeasurableSet E → 0 < physicalExit .future D z E → packingDim E=(n:ℝ≥0∞)+2 := by sorry

/-- The actual fundamental heat kernel, extended by zero at nonpositive lag. -/
def heatKernel {n : ℕ} (x : Space n) (t : ℝ) : ℝ :=
  if 0< t then (4*Real.pi*t)^(-(n:ℝ)/2)*Real.exp (-‖x‖^2/(4*t)) else 0

def green {n : ℕ} (μ : Measure (ST n)) (z : ST n) : ℝ :=
  heatKernel z.1 z.2.val -
    (∫⁻ y, ENNReal.ofReal (heatKernel (z.1-y.1) (z.2.val-y.2.val)) ∂μ).toReal

def ordinaryValue {n : ℕ} (z : ST n) : Ordinary n := (z.1,z.2.val)

def positiveGreen {n : ℕ} (μ : Measure (ST n)) (z : Ordinary n) : ℝ :=
  if 0< z.2 then green μ (embed z) else 0

/-- One concrete smooth nonnegative probability bump whose support lies strictly
inside the unit parabolic ball. The choice is fixed throughout the estimates. -/
def baseBump (n : ℕ) : ContDiffBump (0 : Ordinary n) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩
def bump (n : ℕ) (ε : ℝ) (z : Ordinary n) : ℝ :=
  (ε^(n+2))⁻¹ * ((baseBump n).normed volume) (ε⁻¹•z.1, (ε^2)⁻¹*z.2)

def smoothedGraph {n : ℕ} (μ : Measure (ST n)) (ε : ℝ) (z : Ordinary n) : ℝ :=
  (∫ y, positiveGreen μ y * bump n ε (z-y)) + ε^4

def smoothedSource {n : ℕ} (μ : Measure (ST n)) (ε : ℝ) (z : Ordinary n) : ℝ :=
  ∫ y, bump n ε (z-ordinaryValue y) ∂μ

def spatialGrad {n : ℕ} (v : Ordinary n → ℝ) (z : Ordinary n) : Space n :=
  gradient (fun x => v (x,z.2)) z.1

def spatialHess {n : ℕ} (v : Ordinary n → ℝ) (z : Ordinary n) : Space n →L[ℝ] Space n :=
  fderiv ℝ (fun x => gradient (fun y => v (y,z.2)) x) z.1

def largestCurvature {n : ℕ} (v : Ordinary n → ℝ) (z : Ordinary n) : ℝ :=
  sSup {a | ∃ e : Space n, ‖e‖=1 ∧ a=inner ℝ (spatialHess v z e) e}

def defect {n : ℕ} (v : Ordinary n → ℝ) (z : Ordinary n) : ℝ :=
  (∑ i : Fin n, coordSecond v z i) - timePartial v z

def opening {n : ℕ} (v : Ordinary n → ℝ) (a0 : ℝ) (z : Ordinary n) : ℝ :=
  max a0 (max (largestCurvature v z) (max (-timePartial v z) (‖spatialGrad v z‖^2/(2*v z))))

def contactVertex {n : ℕ} (v : Ordinary n → ℝ) (a : ℝ) (z : Ordinary n) : Ordinary n :=
  (z.1 - a⁻¹ • spatialGrad v z, z.2 + v z/a - ‖spatialGrad v z‖^2/(2*a^2))

def jacobian {n : ℕ} (v : Ordinary n → ℝ) (a : ℝ) (z : Ordinary n) : ℝ :=
  LinearMap.det (fderiv ℝ (contactVertex v a) z).toLinearMap

def spatialDet {n : ℕ} (v : Ordinary n → ℝ) (a : ℝ) (z : Ordinary n) : ℝ :=
  LinearMap.det ((ContinuousLinearMap.id ℝ (Space n) - a⁻¹ • spatialHess v z).toLinearMap)

def fisher {n : ℕ} (φ v : Ordinary n → ℝ) : ℝ :=
  ∫ z, φ z^2 * ‖spatialGrad v z‖^2 / v z

def sourceEntropy {n : ℕ} (φ f : Ordinary n → ℝ) : ℝ :=
  ∫ z, φ z^2 * f z * Real.log (f z)

def sourceMass {n : ℕ} (φ f : Ordinary n → ℝ) : ℝ := ∫ z, φ z^2 * f z

/-- Numbered Lemma 1: positive compact carrier with mass growth, exact zero Green value,
and pointwise bound throughout every actual parabolic ball. -/
theorem lemma_1 (n : ℕ) (hn : 1≤ n) (D V : Set (ST n))
    (hD : IsOpen D) (hOrigin : (0,⟨0⟩)∈D) (hV : IsOpen V)
    (hTime : ∀ z∈V, 0< z.2.val) (s : ℝ) (hS : (n:ℝ)+1< s)
    (hDim : ENNReal.ofReal s < upperDim ((physicalExit .future D (0,⟨0⟩)).restrict V)) :
    let μ := physicalExit .future D (0,⟨0⟩)
    ∃ F : Set (ST n), IsCompact F ∧ F⊆V ∧ 0<μ F ∧
      ∃ C r0 : ℝ, 0< C ∧ 0< r0 ∧ ∀ z∈F, green μ z=0 ∧
        ∀ r > 0, r< r0 → μ (Metric.ball z r)≤ ENNReal.ofReal (C*r^s) ∧
          ∀ w ∈ Metric.ball z r, green μ w≤ C*r^(s-(n:ℝ)) := by sorry

/-- Numbered Lemma 2: the literal regularization, real fixed squared cutoff and
liminf/limsup rates, without assuming either inequality. -/
theorem lemma_2 (n : ℕ) (hn : 1≤ n) (D F U A V : Set (ST n))
    (hD : IsOpen D) (hOrigin : (0,⟨0⟩)∈D) (hDproper : Dᶜ.Nonempty)
    (hF : IsCompact F) (hU : IsOpen U) (hFU : F⊆U) (hK : IsCompact (closure U))
    (hUV : closure U⊆V) (hVT : ∀ z∈V, 0< z.2.val) (hA : IsOpen A) (hFA : F⊆A)
    (s C r0 η T : ℝ) (hs : (n:ℝ)+1< s) (hs' : s<(n:ℝ)+2) (hC : 0< C) (hr : 0< r0)
    (hη : 0≤η) (hT : 0< T)
    (hExcess : (physicalExit .future D (0,⟨0⟩) (closure U\F)).toReal ≤ η)
    (hGrowth : ∀ y∈F, ∀ r>0, r< r0 →
      physicalExit .future D (0,⟨0⟩) (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s))
    (hGreen : ∀ y∈F, ∀ r>0, r< r0 → ∀ w∈Metric.ball y r,
      green (physicalExit .future D (0,⟨0⟩)) w≤ C*r^(s-(n:ℝ)))
    (φ : Ordinary n→ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hRange : ∀ z, φ z^2≤1) (hSupport : embed '' tsupport φ⊆U)
    (hPlateau : ∀ y∈A, φ (ordinaryValue y)^2=1) (hTime : ∀ z∈tsupport φ,T≤ z.2) :
    let μ := physicalExit .future D (0,⟨0⟩)
    let m := (μ F).toReal
    let d := (n:ℝ)+2-s
    (∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), m≤ sourceMass φ (smoothedSource μ ε) ∧ sourceMass φ (smoothedSource μ ε)≤1) ∧
    (((2-d)*m:ℝ):EReal) ≤ liminf (fun ε=>((fisher φ (smoothedGraph μ ε)/Real.log ε⁻¹:ℝ):EReal)) (𝓝[>] (0:ℝ)) ∧
    limsup (fun ε=>((sourceEntropy φ (smoothedSource μ ε)/Real.log ε⁻¹:ℝ):EReal)) (𝓝[>] (0:ℝ)) ≤
      ((d*m+((n:ℝ)+2)*η:ℝ):EReal) := by sorry

/-- Numbered Lemma 3: actual support covering, true Jacobian and determinant factors. -/
theorem lemma_3 (n : ℕ) (hn : 1≤ n) (B t0 : ℝ) (hB : 0< B)
    (S : Set (Ordinary n)) (hS : IsCompact S) (hSn : S.Nonempty) (hST : ∀ z∈S,t0< z.2) :
    ∃ a0≥(1:ℝ), ∃ D : Set (Ordinary n), IsOpen D ∧ IsCompact (closure D) ∧
      closure D⊆{z | t0< z.2} ∧ S⊆D ∧
      ∀ v : Ordinary n→ℝ, ContDiff ℝ 2 v → (∀ z, 0< v z) → (∀ z,t0≤ z.2→v z≤ B) →
        ∀ a≥ a0, S⊆contactVertex v a '' (D∩{z | opening v a0 z≤ a}) ∧
          ∀ z, opening v a0 z≤ a →
            0≤ jacobian v a z ∧ jacobian v a z=(1+timePartial v z/a)*spatialDet v a z ∧
            jacobian v a z≤(1-defect v z/(((n:ℝ)+1)*a))^(n+1) ∧
            (1-defect v z/(((n:ℝ)+1)*a))^(n+1)≤ Real.exp (-defect v z/a) := by sorry

/-- Numbered Lemma 4: actual area loss, leading coefficient exactly one. -/
theorem lemma_4 (n : ℕ) (hn : 1≤ n) (φ : Ordinary n→ℝ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφn : (tsupport φ).Nonempty)
    (B t0 : ℝ) (hB : 0< B) (hTime : ∀ z∈tsupport φ,t0< z.2) :
    ∃ a0≥(1:ℝ), ∃ D : Set (Ordinary n), ∃ C : ℝ,
      IsOpen D ∧ IsCompact (closure D) ∧ closure D⊆{z | t0< z.2} ∧ tsupport φ⊆D ∧ 0≤ C ∧
      ∀ v : Ordinary n→ℝ, ContDiff ℝ 2 v → (∀ z,0< v z) → (∀ z,t0≤ z.2→v z≤ B) →
        (∀ z,t0< z.2→0≤ defect v z) → sourceMass φ (defect v)≤1 →
        ∀ a≥ a0, let X := ∫ z in D, φ z^2*(1-{w | opening v a0 w≤ a}.indicator (jacobian v a) z)
          0≤ X ∧ X≤ sourceMass φ (defect v)/a+C/(a*Real.sqrt a) := by sorry

/-- Numbered Proposition 1: integrated opening with the true entropy and uniform logarithmic loss. -/
theorem proposition_1 (n : ℕ) (hn : 1≤ n) (φ : Ordinary n→ℝ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφn : (tsupport φ).Nonempty)
    (B t0 m A : ℝ) (hB : 0< B) (hm : 0< m) (hA : 0≤ A)
    (hTime : ∀ z∈tsupport φ,t0< z.2) :
    ∃ a0≥(1:ℝ), ∃ C≥(0:ℝ),
      ∀ v : Ordinary n→ℝ, ContDiff ℝ 2 v → (∀ z,0< v z) → (∀ z,t0≤ z.2→v z≤ B) →
        (∀ z,t0< z.2→0≤ defect v z) → ∀ ℓ≥(0:ℝ),
          m≤ sourceMass φ (defect v) → sourceMass φ (defect v)≤1 →
          sourceEntropy φ (defect v)≤ A*(1+ℓ) →
          let Y := ∫ z, φ z^2*opening v a0 z
          fisher φ v/2≤ Y ∧ Y≤ sourceEntropy φ (defect v)+C*Real.log (2+ℓ) := by sorry

/-- Actual stationary length-biased renewal clock, with unit windows and gap 26+Exp(1). -/
abbrev RenewalData := ℤ→ℝ
abbrev Phase := RenewalData×ℝ

def gap (wData : RenewalData) (j : ℤ) : ℝ := 26+max 0 (wData j)
def ordinaryGaps : Measure RenewalData := Measure.infinitePi (fun _ : ℤ => expMeasure 1)
def phaseLaw : Measure Phase :=
  (1/27:ℝ≥0∞) • ((ordinaryGaps.prod volume).restrict {w | 0≤ w.2 ∧ w.2< gap w.1 0})

def palmPoint (wData : RenewalData) (j : ℤ) : ℝ :=
  if 0≤ j then ∑ i ∈ Finset.range j.toNat, gap wData (i:ℤ)
  else -(∑ i ∈ Finset.range (-j).toNat, gap wData (-((i:ℤ)+1)))

def onset (w : Phase) (j : ℤ) : ℝ := palmPoint w.1 j-w.2

def openWindows (scale : ℝ) (w : Phase) : Set ℝ :=
  ⋃ j:ℤ, Ioo (scale*onset w j) (scale*(onset w j+1))

def physicalWindowSet (ℓ2 : ℝ) (u : ℤ→ℝ) : Set ℝ :=
  ⋃ j:ℤ, Ioo (u j) (u j+ℓ2)

def fixedListTarget (C : Set (Space 1)) (B : ℕ) (a : ℝ) (u : ℕ→ℤ→ℝ) (N : Option ℕ) : Set (ST 1) :=
  {z | z.1∈C ∧ ∀ j : ℕ, (N=none ∨ ∃ k, N=some k ∧ j< k) →
    z.2.val ∉ physicalWindowSet (a/(B:ℝ)^j) (u j)}

def fixedHittingDefect (D : Set (ST 1)) (c : Orientation) (z : ST 1) (H : ℝ) : ℝ :=
  ∫ p, (if firstOutside c Dᶜ z p=(∞ : ℝ≥0∞) then 1 else
      1-Real.exp (-(firstOutside c Dᶜ z p).toReal/H^2)) ∂canonicalWiener 1

/-- Numbered Lemma 5, arbitrary nonempty compact spatial sets and deterministic finite/infinite clocks. -/
theorem lemma_5 (B : ℕ) (hB : 32≤ B) (hEven : Even B) (a : ℝ) (ha : 0< a)
    (u : ℕ→ℤ→ℝ) (hSep : ∀ k i j, i< j → 26*a/(B:ℝ)^k≤ u k j-u k i)
    (C : Set (Space 1)) (hC : IsCompact C) (hCn : C.Nonempty)
    (N : Option ℕ) (c : Orientation) :
    (∀ z : ST 1, z.1∈C →
      (canonicalWiener 1) {p | firstOutside c (fixedListTarget {z.1} B a u N)ᶜ z p≤ ENNReal.ofReal (5*a)}
        ≥ (2:ℝ≥0∞)^(-12:ℝ)) ∧
    ∀ z : ST 1, ∀ H>0,
      (∀ᵐ p ∂canonicalWiener 1, firstOutside c (fixedListTarget C B a u N)ᶜ z p<(∞ : ℝ≥0∞)) ∧
      fixedHittingDefect (fixedListTarget C B a u N) c z H≤ min 1 (65536*(Real.sqrt a+Metric.infDist z.1 C)/H) := by sorry

abbrev Word (k : ℕ) := Fin k→Bool
abbrev Digits := ℕ→Bool

def b : ℝ := (1/2:ℝ)^18
def bit (e : Bool) : ℝ := if e then 1 else 0
def realPoint (x : ℝ) : Space 1 := WithLp.toLp 2 (fun _=> x)

def cantorValue (ρ : ℝ) (e : Digits) : ℝ := -b*(∑' j, bit (e j)*ρ^j)
def physicalCantor (ρ : ℝ) : Set (Space 1) := Set.range (fun e => realPoint (cantorValue ρ e))
def labelGroup (ρ : ℝ) (k : ℕ) (e : Word k) : Set (Space 1) :=
  (fun u : Digits => realPoint (cantorValue ρ u)) '' {u | ∀ i:Fin k, u i=e i}
def normalGroup (ρ : ℝ) (k : ℕ) (e : Word k) : Set (Space 1) :=
  (fun x => (ρ^(k-1))⁻¹ • x) '' labelGroup ρ k e
def normalCantor (ρ : ℝ) (k : ℕ) : Set (Space 1) := ⋃ e:Word k, normalGroup ρ k e

def normalRepresentative (ρ : ℝ) (k : ℕ) (e : Word k) : Space 1 :=
  realPoint (-b*(∑ i:Fin k, bit (e i)*ρ^i.val)/ρ^(k-1))
def representativeArray (ρ : ℝ) (k : ℕ) : Set (Space 1) := Set.range (normalRepresentative ρ k)
def siblingPair (ρ : ℝ) (k : ℕ) (e : Word k) : Set (Space 1) :=
  {normalRepresentative ρ k e, normalRepresentative ρ k (fun i => if i.val+1=k then !e i else e i)}

def groupMark (A : Word k → Set (Space 1)) (x : Space 1) : Word k :=
  if h : ∃ e, x∈A e then h.choose else fun _=> false

/-- The two points are centered for the symmetric two-ray calculation. The
distance is the paper's b; all launches and hits are translated together. -/
def pairPoint (side : Bool) : Space 1 := realPoint (if side then -b/2 else b/2)
def pairPoints : Set (Space 1) := {pairPoint false,pairPoint true}
def pairTarget (w : Phase) : Set (ST 1) := {z | z.1∈pairPoints ∧ z.2.val∉openWindows 1 w}
def pairState (side : Bool) (t : ℝ) : ST 1 := (pairPoint side,⟨t⟩)
def pairInputLaw : Measure (Phase×(ℝ×Paths 1)) := phaseLaw.prod (volume.prod (canonicalWiener 1))
def pairTime (side : Bool) (w : Phase) (s : ℝ) (p : Paths 1) : ℝ≥0∞ :=
  firstOutside .future (pairTarget w)ᶜ (pairState side s) p
def pairArrival (side : Bool) (v : Phase×(ℝ×Paths 1)) : ST 1 :=
  movingPoint .future (pairState side v.2.1) v.2.2 (pairTime side v.1 v.2.1 v.2.2).toNNReal
def pairJoint (side target : Bool) : Measure ((Phase×ℝ)×ℝ) :=
  Measure.map (fun v => ((v.1,(pairArrival side v).2.val),v.2.1))
    (pairInputLaw.restrict {v | pairTime side v.1 v.2.1 v.2.2<(∞ : ℝ≥0∞) ∧
      (pairArrival side v).1=pairPoint target})
def pairOutput (f : ℝ→ℝ≥0∞) (side target : Bool) : Measure (Phase×ℝ) :=
  Measure.map Prod.fst ((pairJoint side target).withDensity (f∘Prod.snd))

def qNorm {X : Type*} [MeasurableSpace X] (μ : Measure X) (q : ℝ) (f : X→ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, (f x)^q ∂μ)^(1/q)

def pairGain (θ : ℝ) : ℝ := 205/1000-(θ/2)*(1024+6*27)

/-- Numbered Lemma 6, true physically returned pair output, joint density existence and averaged q norm. -/
theorem lemma_6 (θ : ℝ) (hθ : 0<θ) (hθ' : θ≤1/4)
    (f0 f1 : ℝ→ℝ≥0∞) (h0 : Measurable f0) (h1 : Measurable f1) :
    ∃ T : Bool→(Phase×ℝ)→ℝ≥0∞, (∀ i,Measurable (T i)) ∧
      (∀ i, pairOutput f0 false i + pairOutput f1 true i=(phaseLaw.prod volume).withDensity (T i)) ∧
      (∫⁻ w, ∫⁻ t, (T false (w,t))^(1+θ)+(T true (w,t))^(1+θ) ∂volume ∂phaseLaw)^(1/(1+θ):ℝ) ≤
      ENNReal.ofReal (1 - pairGain θ*θ/(27*(1+θ)))*qNorm volume (1+θ) (fun t=> f0 t+f1 t) := by sorry

abbrev Older (n : ℕ) := Fin n→Phase
abbrev Env (n : ℕ) := Older n×Phase
abbrev ListIn (n k : ℕ) := Older n×(ℝ×Word k)
abbrev ListOut (n k : ℕ) := Env n×(ℝ×Word k)

def olderLaw (n : ℕ) : Measure (Older n) := Measure.pi (fun _=> phaseLaw)
def listInReference (n k : ℕ) : Measure (ListIn n k) := (olderLaw n).prod (volume.prod Measure.count)
def listOutReference (n k : ℕ) : Measure (ListOut n k) := ((olderLaw n).prod phaseLaw).prod (volume.prod Measure.count)

def listWindows (B n : ℕ) (w : Env n) (j : Fin (n+1)) : Set ℝ :=
  openWindows ((B:ℝ)^(n-j.val)) (Fin.lastCases w.2 w.1 j)

def listTarget (B n : ℕ) (w : Env n) (C : Set (Space 1)) : Set (ST 1) :=
  {z | z.1∈C ∧ ∀ j : Fin (n+1), z.2.val∉listWindows B n w j}

/-- Arbitrary actual selected labels, including the full set of labels, one
representative per group, and either choice of sibling subcarriers. -/
abbrev SelectedInput (n : ℕ) (E : Type*) := Older n×(ℝ×E)
abbrev SelectedOutput (n : ℕ) (E : Type*) := Env n×(ℝ×E)
abbrev SelectedSample (n : ℕ) (E : Type*) := ((SelectedInput n E×Phase)×Space 1)×Paths 1

def selectedInputRef (n : ℕ) (E : Type*) [MeasurableSpace E] : Measure (SelectedInput n E) :=
  (olderLaw n).prod (volume.prod Measure.count)
def selectedOutputRef (n : ℕ) (E : Type*) [MeasurableSpace E] : Measure (SelectedOutput n E) :=
  ((olderLaw n).prod phaseLaw).prod (volume.prod Measure.count)
def selectedSample {n : ℕ} {E : Type*} [MeasurableSpace E] (κ : Kernel (SelectedInput n E) (Space 1)) :
    Measure (SelectedSample n E) :=
  (((selectedInputRef n E)⊗ₘKernel.const _ phaseLaw)⊗ₘκ.comap Prod.fst measurable_fst).prod (canonicalWiener 1)
def selectedEnv {n : ℕ} {E : Type*} (v : SelectedSample n E) : Env n := (v.1.1.1.1,v.1.1.2)
def selectedStart {n : ℕ} {E : Type*} (v : SelectedSample n E) : ST 1 := (v.1.2,⟨v.1.1.1.2.1⟩)
def selectedTime {n : ℕ} {E : Type*} (B : ℕ) (A : E→Set (Space 1)) (v : SelectedSample n E) :=
  firstOutside .future (listTarget B n (selectedEnv v) (⋃ e,A e))ᶜ (selectedStart v) v.2
def selectedPoint {n : ℕ} {E : Type*} (B : ℕ) (A : E→Set (Space 1)) (v : SelectedSample n E) :=
  movingPoint .future (selectedStart v) v.2 (selectedTime B A v).toNNReal
def selectedMark {E : Type*} [Nonempty E] (A : E→Set (Space 1)) (x : Space 1) : E :=
  if h:x∈⋃e,A e then (Set.mem_iUnion.mp h).choose else Classical.choice inferInstance
def selectedJoint {n : ℕ} {E : Type*} [MeasurableSpace E] [Nonempty E]
    (B : ℕ) (A : E→Set (Space 1)) (κ : Kernel (SelectedInput n E) (Space 1)) :
    Measure (SelectedOutput n E×SelectedInput n E) :=
  Measure.map (fun v=>((selectedEnv v,((selectedPoint B A v).2.val,
        selectedMark A (selectedPoint B A v).1)),v.1.1.1))
    ((selectedSample κ).restrict {v | (selectedStart v).2.val∈openWindows 1 v.1.1.2 ∧ selectedTime B A v<(∞ : ℝ≥0∞)})

/-- Original Lemma 7 in a single uniform statement: the complete list,
the representative array, and each isolated sibling pair are all
specializations of the explicitly selected carrier. Positive subkernels
of that actual smaller-carrier output are allowed, not a restriction of
the already-computed full physical output. -/
theorem lemma_7 (B n k : ℕ) (hB : 32≤ B) (hEven : Even B) (hk : 0< k) (ρ : ℝ)
    (hρ : 0<ρ) (hSmall : ρ≤(1/2:ℝ)^8) (hSep : 2*ρ≤ b)
    (E : Type*) [Fintype E] [Nonempty E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (label : E↪Word k) (A : E→Set (Space 1))
    (hCompact : ∀ e,IsCompact (A e)) (hNonempty : ∀ e,(A e).Nonempty)
    (hSubset : ∀e,A e⊆normalGroup ρ k (label e))
    (κ : Kernel (SelectedInput n E) (Space 1)) [IsMarkovKernel κ]
    (hSupp : ∀ i:SelectedInput n E,∀ᵐ x∂κ i,x∈A i.2.2)
    (R : Measure (SelectedOutput n E×SelectedInput n E)) (hR : R≤ selectedJoint B A κ)
    (f : SelectedInput n E→ℝ≥0∞) (hf : Measurable f) :
    ∃g : SelectedOutput n E→ℝ≥0∞, Measurable g ∧
      Measure.map Prod.fst (R.withDensity (f∘Prod.snd))=(selectedOutputRef n E).withDensity g ∧
      qNorm (selectedOutputRef n E) (3/2) g≤ ENNReal.ofReal (2^100*(Real.sqrt ((B:ℝ)^n))^4)*
        qNorm (selectedInputRef n E) (3/2) f := by sorry

/-- First permitted hit of arbitrary compact spatial set under the actual newest unit clock. -/
def unitTarget (C : Set (Space 1)) (w : Phase) : Set (ST 1) :=
  {z | z.1∈C ∧ z.2.val∉openWindows 1 w}

def markedOutput {k : ℕ} (A : Word k→Set (Space 1)) (C : Set (Space 1))
    (w : Phase) (z : ST 1) : Measure (ℝ×Word k) :=
  Measure.map (fun s => (s.2.val,groupMark A s.1)) (physicalExit .future (unitTarget C w)ᶜ z)

def totalVariation {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ≥0∞ :=
  if h : IsFiniteMeasure μ ∧ IsFiniteMeasure ν then
    letI : IsFiniteMeasure μ := h.1
    letI : IsFiniteMeasure ν := h.2
    (μ.toSignedMeasure-ν.toSignedMeasure).totalVariation univ
  else (∞ : ℝ≥0∞)

/-- Original Lemma 8: the dyadic source parameter ρ=2^(-M), every
incoming group and position, and the mean of actual signed variation.
The sibling pair consists of both final bits of the same parent. -/
theorem lemma_8 (M k : ℕ) (hM : 19≤ M)
    (e : Word (k+1)) (x : Space 1) (hx : x∈normalGroup ((1/2:ℝ)^M) (k+1) e) (t : ℝ) :
    let ρ := (1/2:ℝ)^M
    let A := normalGroup ρ (k+1)
    let z := (normalRepresentative ρ (k+1) e, (⟨t⟩:Time))
    let P := {normalRepresentative ρ (k+1) (Fin.lastCases false (fun j=> e j.castSucc)),
      normalRepresentative ρ (k+1) (Fin.lastCases true (fun j=> e j.castSucc))}
    let G := b/ρ-1
    let ξ := b*ρ/(1-ρ)
    (∫⁻ w,totalVariation (markedOutput A P w z)
        (markedOutput A (representativeArray ρ (k+1)) w z) ∂phaseLaw) ≤ ENNReal.ofReal (2/(27*G)) ∧
    (∫⁻ w,totalVariation (markedOutput A (representativeArray ρ (k+1)) w z)
        (markedOutput A (normalCantor ρ (k+1)) w (x,⟨t⟩)) ∂phaseLaw) ≤
        ENNReal.ofReal (2048*ξ/26*(2+1/b)) := by sorry

abbrev Family (N : ℕ) := Fin N→Phase
abbrev StageParam (N : ℕ) := Family N×ℝ

def familyLaw (N : ℕ) : Measure (Family N) := Measure.pi (fun _=> phaseLaw)

def phaseCycle (w : Phase) (t : ℝ) : ℤ := sSup {j:ℤ | onset w j≤ t}

def phasePast (w : Phase) (t : ℝ) : ({j:ℤ // j<0}→ℝ)×ℝ :=
  let j := phaseCycle w t
  (fun i=> w.1 (j+i.val), t-onset w j)

def pastAt {N : ℕ} (r : Fin N→ℝ) (t : ℝ) (w : Family N) :=
  fun j=> phasePast (w j) (t/r j)

def pastMeasurable {N : ℕ} (r : Fin N→ℝ) (t : ℝ) : MeasurableSpace (Family N) :=
  MeasurableSpace.comap (pastAt r t) inferInstance

def newestIndependent {n : ℕ} {X : Type*} (f : StageParam (n+1)→X) : Prop :=
  ∀ w w' : Family (n+1), (∀ i:Fin n, w i.castSucc=w' i.castSucc) → ∀ t, f (w,t)=f (w',t)

def tailTarget {N : ℕ} (C : Set (Space 1)) (r : Fin N→ℝ) (w : Family N) (m : ℕ) : Set (ST 1) :=
  {z | z.1∈C ∧ ∀ j:Fin N, m≤ j.val → z.2.val∉openWindows (r j) (w j)}

def chainTime {N : ℕ} (C : Set (Space 1)) (r : Fin N→ℝ) (w : Family N)
    (z : ST 1) (p : Paths 1) (m : ℕ) : ℝ≥0∞ :=
  firstOutside .future (tailTarget C r w m)ᶜ z p

def tailContact {N : ℕ} (C : Set (Space 1)) (r : Fin N→ℝ) (w : Family N)
    (z : ST 1) (p : Paths 1) (m : ℕ) : ST 1 :=
  movingPoint .future z p (chainTime C r w z p m).toNNReal

/-- A real conditional sample is the generalized inverse of its CDF
evaluated at a uniform random variable, then retracted to the carrier
using an actual given point. This is a measurable realization of any
incoming probability location law, including singular laws. -/
def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if 0< u∧u<1 then sInf {x|u≤ cdf μ x} else 0
abbrev ChainSample (N : ℕ) := Family N×(ℝ×(ℝ×Paths 1))
def chainSampleLaw (N : ℕ) : Measure (ChainSample N) :=
  (familyLaw N).prod (volume.prod ((volume.restrict (Ioo 0 1)).prod (canonicalWiener 1)))
def chainParam {N : ℕ} (v : ChainSample N) : StageParam N := (v.1,v.2.1)
def sampledLocation {N : ℕ} (C : Set (Space 1)) (x0 : Space 1)
    (κ : Kernel (StageParam N) ℝ) (v : ChainSample N) : Space 1 :=
  let x := quantile (κ (chainParam v)) v.2.2.1
  if realPoint x∈C then realPoint x else x0
def chainStart {N : ℕ} (C : Set (Space 1)) (x0 : Space 1)
    (κ : Kernel (StageParam N) ℝ) (v : ChainSample N) : ST 1 := (sampledLocation C x0 κ v, ⟨v.2.1⟩)
def chainStep {N : ℕ} (C : Set (Space 1)) (r : Fin N→ℝ) (x0 : Space 1)
    (κ : Kernel (StageParam N) ℝ) (v : ChainSample N) (m i : Fin N) : Prop :=
  let t := (tailContact C r v.1 (chainStart C x0 κ v) v.2.2.2 m.val).2.val
  i< m ∧ t∈openWindows (r i) (v.1 i) ∧ ∀ j:Fin N,j< i→t∉openWindows (r j) (v.1 j)
def visitsIndex {n : ℕ} (C : Set (Space 1)) (r : Fin (n+1)→ℝ) (x0 : Space 1)
    (κ : Kernel (StageParam (n+1)) ℝ) (i : Fin (n+1)) : Set (ChainSample (n+1)) :=
  {v | ∃ P:List (Fin (n+1)),(Fin.last n::(P++[i])).IsChain (chainStep C r x0 κ v)}
def finalListEvent {n : ℕ} (C : Set (Space 1)) (r : Fin (n+1)→ℝ) (x0 : Space 1)
    (κ : Kernel (StageParam (n+1)) ℝ) (i : Fin (n+1)) : Set (ChainSample (n+1)) :=
  {v | (∃ L:List (Fin (n+1)),(Fin.last n::L).IsChain (chainStep C r x0 κ v) ∧
      (Fin.last n::L).getLast?=some i) ∧ ¬∃ j,chainStep C r x0 κ v i j}
def chainWeight {N : ℕ} (f : StageParam N→ℝ≥0∞) : Measure (ChainSample N) :=
  (chainSampleLaw N).withDensity (fun v=> f (chainParam v))
def finalListSubmeasure {n : ℕ} (C : Set (Space 1)) (r : Fin (n+1)→ℝ) (x0 : Space 1)
    (κ : Kernel (StageParam (n+1)) ℝ) (f : StageParam (n+1)→ℝ≥0∞) (i : Fin (n+1)) :
    Measure (Family (n+1)×(ℝ×Space 1)) :=
  Measure.map (fun v=>(v.1,((tailContact C r v.1 (chainStart C x0 κ v) v.2.2.2 0).2.val,
      (tailContact C r v.1 (chainStart C x0 κ v) v.2.2.2 0).1)))
    ((chainWeight f).restrict (finalListEvent C r x0 κ i ∩
      {v | chainTime C r v.1 (chainStart C x0 κ v) v.2.2.2 i.val<(∞ : ℝ≥0∞)}))

/-- Original Lemma 9: literal causal past and newest independence, true same-path
first-hit chain, both visit and final-list total-mass estimates. -/
theorem lemma_9 (B n : ℕ) (hB : 32≤ B) (hEven : Even B) (a : ℝ) (ha : 0< a)
    (C : Set (Space 1)) (hC : IsCompact C) (x0 : Space 1) (hx0 : x0∈C)
    (κ : Kernel (StageParam (n+1)) ℝ) [IsMarkovKernel κ]
    (f : StageParam (n+1)→ℝ≥0∞) (hf : Measurable f)
    (hκInd : newestIndependent (fun v=>κ v)) (hfInd : newestIndependent f)
    (hκPast : ∀ t, Measurable[pastMeasurable (fun j:Fin (n+1)=> a/(B:ℝ)^j.val) t] (fun w=>κ (w,t)))
    (hfPast : ∀ t, Measurable[pastMeasurable (fun j:Fin (n+1)=> a/(B:ℝ)^j.val) t] (fun w=> f (w,t)))
    (hClosed : ∀ w t (i:Fin (n+1)), i.val< n → t∈openWindows (a/(B:ℝ)^i.val) (w i) → f (w,t)=0)
    (i : Fin (n+1)) (hi : i.val< n) :
    let r : Fin (n+1)→ℝ := fun j=> a/(B:ℝ)^j.val
    let cost := ENNReal.ofReal (3/(27*65537:ℝ)*(65537*Real.sqrt ((B:ℝ)⁻¹))^(n-i.val))
    let ν := chainWeight f
    ν (visitsIndex C r x0 κ i) ≤ cost*ν univ ∧
      (finalListSubmeasure C r x0 κ f i) univ≤ cost*ν univ := by sorry

abbrev AllClocks := ℕ→Phase

def allClockLaw : Measure AllClocks := Measure.infinitePi (fun _=> phaseLaw)
def parameterRho (M : ℕ) : ℝ := (1/2:ℝ)^M
def clockTheta (M : ℕ) : ℝ := if M=43 then 5/(2:ℝ)^19 else (1/2:ℝ)^21
def clockGamma (M : ℕ) : ℝ := if M=43 then 68171701/(10:ℝ)^15 else clockTheta M/560

def stageTarget (ρ : ℝ) (k : ℕ) (w : Older k) : Set (ST 1) :=
  {z | z.1∈physicalCantor ρ ∧ ∀ j:Fin k, z.2.val∉openWindows (ρ^(2*j.val)) (w j)}

def stageInput (η : Measure (ST 1)) (k : ℕ) : Measure (Older k×(ST 1×Paths 1)) :=
  (olderLaw k).prod (η.prod (canonicalWiener 1))

def stageTime (ρ : ℝ) (k : ℕ) (v : Older k×(ST 1×Paths 1)) : ℝ≥0∞ :=
  firstOutside .future (stageTarget ρ k v.1)ᶜ v.2.1 v.2.2

def stagePoint (ρ : ℝ) (k : ℕ) (v : Older k×(ST 1×Paths 1)) : ST 1 :=
  movingPoint .future v.2.1 v.2.2 (stageTime ρ k v).toNNReal

def stageJoint (ρ : ℝ) (η : Measure (ST 1)) (k : ℕ) : Measure (ListIn k k) :=
  Measure.map (fun v=>(v.1,((stagePoint ρ k v).2.val,groupMark (labelGroup ρ k) (stagePoint ρ k v).1)))
    ((stageInput η k).restrict {v | stageTime ρ k v<(∞ : ℝ≥0∞)})

def stageEnergy (ρ : ℝ) (η : Measure (ST 1)) (k : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ((stageJoint ρ η k).rnDeriv (listInReference k k) v)^q ∂listInReference k k

/-- Proposition 2: the two original parameter rows, actual independent stationary clocks
and actual conditional time/label law. Joint density existence identifies the conditional
law almost everywhere by Fubini; no row, column or correction estimates are hypotheses. -/
theorem proposition_2 (M : ℕ) (hM : M=43∨M=66) (η : Measure (ST 1)) [IsFiniteMeasure η]
    (hAC : stageJoint (parameterRho M) η 0 ≪ listInReference 0 0)
    (hE : stageEnergy (parameterRho M) η 0 (1+clockTheta M)<(∞ : ℝ≥0∞)) :
    let ρ := parameterRho M
    let q := 1+clockTheta M
    let γ := clockGamma M
    (∀ k, stageJoint ρ η k ≪ listInReference k k) ∧
      ∀ k, stageEnergy ρ η (k+1) q≤ ENNReal.ofReal (1-γ)*stageEnergy ρ η k q := by sorry

def infiniteTarget (ρ : ℝ) (w : AllClocks) : Set (ST 1) :=
  {z | z.1∈physicalCantor ρ ∧ ∀ j:ℕ, z.2.val∉openWindows (ρ^(2*j)) (w j)}

def mixedHit (η : Measure (ST 1)) (c : Orientation) (C : Set (ST 1)) : Measure (ST 1) :=
  Measure.map (fun v=> movingPoint c v.1 v.2 (firstOutside c Cᶜ v.1 v.2).toNNReal)
    ((η.prod (canonicalWiener 1)).restrict {v | firstOutside c Cᶜ v.1 v.2<(∞ : ℝ≥0∞)})

def sourceGauge (s A r : ℝ) : ℝ := r^s*(Real.log (Real.exp 1/r))^A

def gaugeMeasure (s A : ℝ) : Measure (ST 1) := Measure.mkMetric
  (fun d => if d=0 then 0 else if d=(∞ : ℝ≥0∞) then (∞ : ℝ≥0∞) else ENNReal.ofReal (sourceGauge s A d.toReal))

def exponent (M : ℕ) (θ γ : ℝ) : ℝ := 2-Real.log (1-γ)/((M:ℝ)*θ*Real.log 2)
def logPower (θ : ℝ) : ℝ := 16+6/θ

/-- Numbered Lemma 10: exact clockwise physical infinite hit before seven,
monotone exhaustion by submeasures with the stated logarithmic gauge. -/
theorem lemma_10 (M : ℕ) (hM : M=43∨M=66) (η : Measure (ST 1)) [IsProbabilityMeasure η]
    (hAC : stageJoint (parameterRho M) η 0 ≪ listInReference 0 0)
    (hE : stageEnergy (parameterRho M) η 0 (1+clockTheta M)<(∞ : ℝ≥0∞)) :
    let ρ := parameterRho M
    let s := exponent M (clockTheta M) (clockGamma M)
    let A := logPower (clockTheta M)
    ∀ᵐ w ∂allClockLaw,
      let μ := (mixedHit η .future (infiniteTarget ρ w)).restrict {z | z.2.val<7}
      μ ≪ gaugeMeasure s A ∧
      ∃ σ : ℕ→Measure (ST 1), Monotone σ ∧ (∀ N,σ N≤μ) ∧
        (∀ E : Set (ST 1), MeasurableSet E→(⨆ N,σ N E)=μ E) ∧
        ∀ N, ∃ C>0, ∃ δ>0, ∀ z:ST 1, ∀ r>0, r<δ→
          σ N (Metric.ball z r)≤ ENNReal.ofReal (C*sourceGauge s A r) := by sorry

def entranceWeight (C : Set (Space 1)) (y : Space 1) : ℝ :=
  heatKernel y 1 * min 1 ((Metric.infDist y C)^2)

def entranceLaw (C : Set (Space 1)) (t : ℝ) : Measure (ST 1) :=
  let Z : ℝ := ∫ y, entranceWeight C y
  Measure.map (fun y : Space 1=>(y,(⟨t⟩:Time)))
    (volume.withDensity (fun y=> ENNReal.ofReal (entranceWeight C y/Z)))

def boundedBlock (ρ : ℝ) (w : AllClocks) : Set (ST 1) :=
  infiniteTarget ρ w ∩ {z | z.2.val∈Icc 0 7}

def referenceBlockLaw (ρ : ℝ) (w : AllClocks) (c : Orientation) : Measure (ST 1) :=
  mixedHit (entranceLaw (physicalCantor ρ) (if c=.future then 0 else 7)) c (boundedBlock ρ w)

/-- Numbered Lemma 11: one fixed realization, every exterior pole and both time directions.
The reference law is the actual weighted entrance, not assumed to dominate the target. -/
theorem lemma_11 :
    let ρ := parameterRho 66
    let s := exponent 66 (clockTheta 66) (clockGamma 66)
    let A := logPower (clockTheta 66)
    ∃ w : AllClocks, ∀ c : Orientation, ∀ z∉boundedBlock ρ w,
      physicalExit c (boundedBlock ρ w)ᶜ z ≪ referenceBlockLaw ρ w c ∧
      referenceBlockLaw ρ w c ≪ gaugeMeasure s A := by sorry

/-- Unnumbered normalized-contact uniqueness remark, tested by the actual derivative
of every smooth graph with zero spatial Hessian, not an abstract determinant premise. -/
def positiveValueSlope {n : ℕ} (a : ℝ) : Set (ℝ×Space n) :=
  {r | 0< r.1-‖r.2‖^2/(2*a)}
def alteredVertex {n : ℕ} (a : ℝ) (F : ℝ×Space n→ℝ) (v : Ordinary n→ℝ) (z : Ordinary n) : Ordinary n :=
  (z.1-a⁻¹•spatialGrad v z,z.2+F (v z,spatialGrad v z))

theorem normalized_contact_remark (n : ℕ) (a : ℝ) (ha : 0< a) (F : ℝ×Space n→ℝ)
    (hF : ∀ r∈positiveValueSlope (n:=n) a,DifferentiableAt ℝ F r)
    (h0 : F (0,0)=0) (hCont : ContinuousWithinAt F (positiveValueSlope a) (0,0))
    (hDet : ∀ v : Ordinary n→ℝ, ContDiff ℝ 2 v → ∀ z : Ordinary n,
      (v z,spatialGrad v z)∈positiveValueSlope a → spatialHess v z=0 →
      LinearMap.det ((fderiv ℝ (alteredVertex a F v) z).toLinearMap)=1+timePartial v z/a) :
    ∀ r∈positiveValueSlope a, F r=(r.1-‖r.2‖^2/(2*a))/a := by sorry

/-- Literal introductory half-space benchmark: actual elapsed-time/tangential law
with the printed strictly positive density, every pole and both clocks. -/
def tangential {n : ℕ} (i : Fin (n+1)) (x : Space (n+1)) : Space n :=
  WithLp.toLp 2 (fun j=> x (i.succAbove j))
def elapsed {n : ℕ} (c : Orientation) (z w : ST n) : ℝ :=
  match c with | .past => z.2.val-w.2.val | .future => w.2.val-z.2.val

def halfDensity {n : ℕ} (b u : ℝ) (y : Space n) : ℝ :=
  if 0< u then b*(4*Real.pi)^(-((n:ℝ)+1)/2)*u^(-((n:ℝ)+3)/2)*
    Real.exp (-(b^2+‖y‖^2)/(4*u)) else 0

theorem halfspace_benchmark (n : ℕ) (i : Fin (n+1)) (b : ℝ) (hb : 0< b)
    (c : Orientation) (z : ST (n+1)) :
    let μ := physicalExit c {x | x.1 i < z.1 i+b} z
    μ univ=1 ∧ upperDim μ=(n:ℝ≥0∞)+2 ∧
    (∀ u>0, ∀ y:Space n, 0< halfDensity b u y) ∧
    ∀ H : ℝ×Space n→ℝ≥0∞, Measurable H →
      (∫⁻ w,H (elapsed c z w,tangential i w.1) ∂μ) =
        ∫⁻ u, ∫⁻ y,H (u,y)*ENNReal.ofReal (halfDensity b u (y-tangential i z.1)) ∂volume ∂volume := by sorry

/-- Both strict final exponent comparisons from the exact Appendix parameters.
The 10,368 panel estimates and analytic entropy are also retained as direct proof audits. -/
theorem parameter_exponents :
    2+1/4170 < exponent 43 (clockTheta 43) (clockGamma 43) ∧
    2+1/26000 < exponent 66 (clockTheta 66) (clockGamma 66) := by sorry

end
end PalomarQ22
